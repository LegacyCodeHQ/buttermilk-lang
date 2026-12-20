import Buttermilk.MatchLower
import Buttermilk.TransitionSystem

namespace Buttermilk.ModelCheck

private abbrev Check := Except String

private structure Visit where
  state : Result
  path : List String

private def Visit.trace (v : Visit) : String :=
  String.intercalate " -> " ("initial" :: v.path) ++ " = " ++ v.state.show

private structure Graph where
  visits : List Visit
  edges : List (Result × String × Result) := []
  closed : Bool := true

private def call (p : IR.Program) (f : IR.Function) (s : Result) : Check Result := do
  let some r := IR.evalBodyIR p evalFuel (IR.bindNames f.params [s]) f.steps f.returnValue
    | throw s!"could not evaluate {f.name} on {s.show}"
  return r

/-- Queue complete values once. Still record every edge into an old state. -/
private def search (p : IR.Program) (start : Result) (actions : List IR.Function)
    (depth : Nat) : Check Graph := do
  let mut g : Graph := { visits := [⟨start, []⟩] }
  let mut frontier := g.visits
  for level in [:depth + 1] do
    if frontier.isEmpty then break
    let mut fresh := []
    for v in frontier do
      for f in actions do
        let dest ← call p f v.state
        if !g.visits.any (·.state == dest) then
          if level == depth then
            g := { g with closed := false }
            continue
          let next : Visit := ⟨dest, v.path ++ [f.name]⟩
          fresh := next :: fresh
          g := { g with visits := next :: g.visits }
        g := { g with edges := (v.state, f.name, dest) :: g.edges }
    frontier := fresh.reverse
  return { g with visits := g.visits.reverse, edges := g.edges.reverse }

private def observe (path : String) (s : Result) : Check Result := do
  if path == "$" then return s
  let some r := s.project ((path.splitOn ".").map fun n => ⟨n, ⟨1, 1⟩⟩)
    | throw s!"missing {path} in {s.show}"
  return r

private def bodyOf (p : IR.Program) (ty : String) : Check IR.TypeBody := do
  let some decl := p.types.find? (·.name == ty) | throw s!"unknown type {ty}"
  return decl.body

/-- Reject impossible observations before a conditional check can pass vacuously. -/
private def validateTag (p : IR.Program) (ty path tag : String) : Check Unit := do
  let mut current := ty
  if path != "$" then
    for field in path.splitOn "." do
      let candidates ← match ← bodyOf p current with
        | .parts fields => pure fields
        | .choices cs => pure (cs.flatMap Prod.snd)
        | _ => throw s!"no fields on {current}"
      let [next] := ((candidates.filter (·.1 == field)).map Prod.snd).eraseDups
        | throw s!"unknown or ambiguous field {field} on {current}"
      current := next
  let .choices cs ← bodyOf p current | throw s!"{current} is not a choice"
  if !cs.any (·.1 == tag) then throw s!"unknown tag {tag} on {current}"

private def matchesTag (path tag : String) (s : Result) : Check Bool := do
  -- A validated field may belong to a different alternative.
  let .ok (.tag t _) := observe path s | return false
  return t == tag

private def checkRule (g : Graph) (p : IR.Program) (functions : List IR.Function)
    (actions : List IR.Function) (ty rule : String) : Check (Option String) := do
  let bad := s!"invalid check {rule}"
  let [kind, spec] := rule.splitOn "=" | throw bad
  let parts := spec.splitOn ":"
  if parts.contains "" then throw bad
  match kind, parts with
  | "always", [name, tag] =>
    let some f := functions.find? (·.name == name) | throw s!"invalid observer {name}"
    validateTag p f.result "$" tag
    for v in g.visits do
      if !(← matchesTag "$" tag (← call p f v.state)) then return some v.trace
  | "reach", [path, tag] | "goal", [path, tag] =>
    validateTag p ty path tag
    let goals ← g.visits.filterM fun v => matchesTag path tag v.state
    if !g.closed then return none
    if goals.isEmpty then return some "target unreachable"
    if kind == "goal" then
      let backwards : TransitionSystem Result String := {
        initial := goals.map (·.state)
        next := fun s => g.edges.filterMap fun (src, a, dst) =>
          if dst == s then some (a, src) else none }
      let canFinish := backwards.explore g.visits.length
      for v in g.visits do
        if !canFinish.contains v.state then return some ("no path from " ++ v.trace)
  | "keep", [_, _] | "sticky", [_, _] | "only", [_, _, _] =>
    let action := if kind == "keep" then parts.headD "" else parts.getLast?.getD ""
    if kind != "sticky" && !actions.any (·.name == action) then throw bad
    match parts with
    | [first, second] =>
      if kind == "keep" then
        for v in g.visits do discard <| observe second v.state
      else validateTag p ty first second
    | [path, tag, _] => validateTag p ty path tag
    | _ => throw bad
    for (src, a, dst) in g.edges do
      let violated ← match kind, parts with
        | "keep", [name, path] => do
          let old ← observe path src
          pure (a == name && old != (← observe path dst))
        | "sticky", [path, tag] => do
          let before ← matchesTag path tag src
          pure (before && !(← matchesTag path tag dst))
        | "only", [path, tag, allowed] => do
          let before ← matchesTag path tag src
          pure (!before && (← matchesTag path tag dst) && a != allowed)
        | _, _ => throw bad
      if violated then
        let some prev := g.visits.find? (·.state == src) | throw "missing predecessor"
        return some (Visit.trace ⟨dst, prev.path ++ [a]⟩)
  | _, _ => throw bad
  return none

/-- The caller has already run the ordinary program checks. -/
def run (file : File) (initial : String) (depth : Nat) (args : List String) :
    Except String (Nat × String) := do
  let p := IR.lowerSource "model" file
  let some seed := p.values.find? (·.name == initial) | throw s!"unknown value {initial}"
  let some start := IR.evalExpr p evalFuel [] seed.value | throw "cannot evaluate initial state"
  let functions := p.functions.filter fun f =>
    f.needs.isEmpty && f.params.map Prod.snd == [seed.type] &&
      (file.fnNamed? f.name).any (fun d => d.pre.isEmpty && d.relations.isEmpty)
  let selected := (args.filter (·.startsWith "step=")).map (fun s => (s.drop 5).toString)
  let actions := functions.filter fun f => f.result == seed.type &&
    (if selected.isEmpty then f.entry else selected.contains f.name)
  for name in selected do
    if !actions.any (·.name == name) then throw s!"invalid transition {name}"
  if actions.isEmpty then throw "no eligible transitions"
  let g ← search p start actions depth
  let summary := s!"{g.visits.length} states, {g.edges.length} edges via " ++
    String.intercalate ", " (actions.map (·.name))
  let mut lines := summary :: g.visits.map Visit.trace
  let mut failed := false
  for rule in args do
    if rule.startsWith "step=" then continue
    if let some failure ← checkRule g p functions actions seed.type rule then
      failed := true
      lines := lines ++ [s!"failed {rule}: {failure}"]
  let status := if g.closed then "closed" else "inconclusive: depth limit reached"
  return (if failed then 1 else if g.closed then 0 else 3, String.intercalate "\n" (lines ++ [status]))

end Buttermilk.ModelCheck
