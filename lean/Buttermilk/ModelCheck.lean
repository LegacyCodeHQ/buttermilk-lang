import Buttermilk.MatchLower
import Buttermilk.Certificate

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
  blocked : List Visit := []

private def call (p : IR.Program) (f : IR.Function) (s : Result) : Check Result := do
  let some r := IR.evalBodyIR p evalFuel (IR.bindNames f.params [s]) f.steps f.returnValue
    | throw s!"could not evaluate {f.name} on {s.show}"
  return r

private def observe (path : String) (s : Result) : Check Result := do
  if path == "$" then return s
  let some r := s.project ((path.splitOn ".").map fun n => ⟨n, ⟨1, 1⟩⟩)
    | throw s!"missing {path} in {s.show}"
  return r

private def bodyOf (p : IR.Program) (ty : String) : Check IR.TypeBody := do
  let some decl := p.types.find? (·.name == ty) | throw s!"unknown type {ty}"
  return decl.body

/-- Reject impossible observations before a conditional check can pass vacuously. -/
private def pathType (p : IR.Program) (ty path : String) : Check String := do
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
  return current

private def validateTag (p : IR.Program) (ty path tag : String) : Check Unit := do
  let current ← pathType p ty path
  let .choices cs ← bodyOf p current | throw s!"{current} is not a choice"
  if !cs.any (·.1 == tag) then throw s!"unknown tag {tag} on {current}"

private def matchesTag (path tag : String) (s : Result) : Check Bool := do
  -- A validated field may belong to a different alternative.
  let .ok (.tag t _) := observe path s | return false
  return t == tag

private structure Action where
  name : String
  perform : Result → Check (Result × List Call)
  guards : List (String × String) := []

private def Action.enabled (a : Action) (s : Result) : Check Bool := do
  for (path, tag) in a.guards do
    if !(← matchesTag path tag s) then return false
  return true

private def testNamed (p : IR.Program) (name : String) : Check IR.Test := do
  let some t := p.tests.find? (·.name == name) | throw s!"unknown test {name}"
  return t

/-- Preserve test locals, inputs and answers. Only the first argument changes. -/
private def fixture (file : File) (p : IR.Program) (ty name field : String) :
    Check Action := do
  let t ← testNamed p name
  let .apply fn (_ :: args) out := t.call | throw s!"expected a state argument in {name}"
  let some f := p.functions.find? (·.name == fn) | throw s!"unknown entry {fn}"
  let some decl := file.fnNamed? fn | throw s!"missing function {fn}"
  unless f.entry && f.params.head?.map Prod.snd == some ty &&
      decl.pre.isEmpty && decl.relations.isEmpty do
    throw s!"{fn} must accept {ty} first without preconditions"
  if (← pathType p f.result field) != ty then throw s!"{field} must return {ty}"
  let expr := IR.Expr.apply fn (.ref .local "#state" ty :: args) out
  return { name, perform := fun s => do
    let some record := IR.runTestIR p [] [("#state", s)] t.steps expr
      | throw s!"{name} could not run on {s.show}, check platform answers"
    return (← observe field record.returns, record.calls) }

private def configure (file : File) (p : IR.Program) (ty : String)
    (functions : List IR.Function) (args : List String) : Check (List Action) := do
  let selected := (args.filter (·.startsWith "step=")).map (fun s => (s.drop 5).toString)
  let cases := args.filter (·.startsWith "case=")
  let ordinary := functions.filter fun f => f.result == ty &&
    (if selected.isEmpty && cases.isEmpty then f.entry else selected.contains f.name)
  for name in selected do
    if !ordinary.any (·.name == name) then throw s!"invalid transition {name}"
  let mut actions : List Action := ordinary.map fun f =>
    { name := f.name, perform := fun s => do return (← call p f s, []) }
  for spec in cases do
    let [name, path] := ((spec.drop 5).toString.splitOn ":") | throw s!"invalid {spec}"
    if actions.any (·.name == name) then throw s!"duplicate action {name}"
    actions := actions ++ [← fixture file p ty name path]
  if actions.isEmpty then throw "no eligible transitions"
  for spec in args.filter (·.startsWith "when=") do
    let [name, path, tag] := (spec.drop 5).toString.splitOn ":" | throw s!"invalid {spec}"
    if !actions.any (·.name == name) then throw s!"unknown action {name}"
    validateTag p ty path tag
    actions := actions.map fun a => if a.name == name then
      { a with guards := (path, tag) :: a.guards } else a
  return actions

private def replay (actions : List Action) (start : Result) (path : List String)
    (expected : Option Result := none) : Check (List String) := do
  let mut current := start
  let mut lines := ["replay=" ++ String.intercalate "," path]
  for name in path do
    let some a := actions.find? (·.name == name) | throw s!"unknown action {name}"
    unless ← a.enabled current do throw s!"disabled {name} on {current.show}"
    let (dest, calls) ← a.perform current
    lines := lines ++ calls.map Call.show ++ [s!"{name} => {dest.show}"]
    current := dest
  if let some target := expected then
    if target != current then throw "replay did not reproduce the reported state"
  return lines

private def witness (actions : List Action) (start : Result) (v : Visit) :
    Check String := do
  if v.path.isEmpty then return v.trace
  return String.intercalate "\n" (v.trace :: (← replay actions start v.path (some v.state)))

/-- Recompute successors independently of the search queue, including
edges beyond the bound. The graph cannot certify its own missing edges. -/
private def auditRoutes (start : Result) (actions : List Action) (depth : Nat)
    (g : Graph) : Check Unit := do
  let mut table := []
  for v in g.visits do
    let mut outgoing := []
    for a in actions do
      if ← a.enabled v.state then
        let (dest, _) ← a.perform v.state
        outgoing := (a.name, dest) :: outgoing
        if g.closed && !g.visits.any (·.state == dest) then throw "open graph marked closed"
    table := (v.state, outgoing) :: table
  let next := fun s => (table.lookup s).getD []
  unless certifyRoutes next start depth (g.visits.map fun v => (v.state, v.path)) do
    throw "invalid or incomplete bounded routes"

/-- Queue complete values once. Still record every edge into an old state. -/
private def search (start : Result) (actions : List Action)
    (depth : Nat) : Check Graph := do
  let mut g : Graph := { visits := [⟨start, []⟩] }
  let mut frontier := g.visits
  for level in [:depth + 1] do
    if frontier.isEmpty then break
    let mut fresh := []
    for v in frontier do
      let enabled ← actions.filterM (·.enabled v.state)
      if enabled.isEmpty then g := { g with blocked := v :: g.blocked }
      for f in enabled do
        let (dest, _) ← f.perform v.state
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

private def checkRule (start : Result) (g : Graph) (p : IR.Program) (functions : List IR.Function)
    (actions : List Action) (ty rule : String) : Check (Option String) := do
  let bad := s!"invalid check {rule}"
  let [kind, spec] := rule.splitOn "=" | throw bad
  let parts := spec.splitOn ":"
  if parts.contains "" then throw bad
  match kind, parts with
  | "probe", [name, path, tag] =>
    let t ← testNamed p name
    let .apply _ _ out := t.call | throw bad
    validateTag p out path tag
    let some record := IR.runTestIR p [] [] t.steps t.call | throw s!"cannot run {name}"
    if !(← matchesTag path tag record.returns) then return some record.returns.show
  | "pair", [first, second, path] =>
    for name in [first, second] do
      if !actions.any (·.name == name) then throw s!"unknown action {name}"
    for v in g.visits do discard <| observe path v.state
    for (src, a, mid) in g.edges do
      if a != first then continue
      for (fromState, b, dst) in g.edges do
        if fromState != mid || b != second then continue
        if (← observe path src) != (← observe path dst) then
          let some prev := g.visits.find? (·.state == src) | throw "missing predecessor"
          return some (← witness actions start ⟨dst, prev.path ++ [a, b]⟩)
  | "always", [name, tag] =>
    let some f := functions.find? (·.name == name) | throw s!"invalid observer {name}"
    validateTag p f.result "$" tag
    for v in g.visits do
      if !(← matchesTag "$" tag (← call p f v.state)) then return some (← witness actions start v)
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
        if !canFinish.contains v.state then return some ("no path from " ++ (← witness actions start v))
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
        return some (← witness actions start ⟨dst, prev.path ++ [a]⟩)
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
  let actions ← configure file p seed.type functions args
  let g ← search start actions depth
  auditRoutes start actions depth g
  let summary := s!"{g.visits.length} states, {g.edges.length} edges via " ++
    String.intercalate ", " (actions.map (·.name))
  let mut lines := summary :: g.visits.map Visit.trace
  let mut failed := false
  for rule in args do
    if ["step=", "case=", "when="].any (rule.startsWith ·) then continue
    if rule.startsWith "replay=" then
      lines := lines ++ (← replay actions start ((rule.drop 7).toString.splitOn ","))
      continue
    if rule.startsWith "terminal=" then
      if !args.contains "deadlock" then throw "terminal requires deadlock"
      let [path, tag] := (rule.drop 9).toString.splitOn ":" | throw s!"invalid {rule}"
      validateTag p seed.type path tag
      continue
    if rule == "deadlock" then
      for v in g.blocked.reverse do
        let mut terminal := false
        for spec in args.filter (·.startsWith "terminal=") do
          let [path, tag] := (spec.drop 9).toString.splitOn ":" | throw s!"invalid {spec}"
          if ← matchesTag path tag v.state then terminal := true
        if !terminal then
          failed := true
          lines := lines ++ ["deadlock: " ++ (← witness actions start v)]
          break
      continue
    if let some failure ← checkRule start g p functions actions seed.type rule then
      failed := true
      lines := lines ++ [s!"failed {rule}: {failure}"]
  let status := if g.closed then "closed" else "inconclusive: depth limit reached"
  return (if failed then 1 else if g.closed then 0 else 3, String.intercalate "\n" (lines ++ [status]))

end Buttermilk.ModelCheck
