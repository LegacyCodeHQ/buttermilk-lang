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
  calls : List (String × Call) := []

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
        let (dest, calls) ← f.perform v.state
        if !g.visits.any (·.state == dest) then
          if level == depth then
            g := { g with closed := false }
            continue
          let next : Visit := ⟨dest, v.path ++ [f.name]⟩
          fresh := next :: fresh
          g := { g with visits := next :: g.visits }
        g := { g with
          edges := (v.state, f.name, dest) :: g.edges,
          calls := calls.map (fun c => (f.name, c)) ++ g.calls }
    frontier := fresh.reverse
  return { g with visits := g.visits.reverse, edges := g.edges.reverse }

private structure Failure where
  message : String
  visit : Option Visit := none

private def Graph.after (g : Graph) (state : Result) (action : String) : Option Result :=
  g.edges.findSome? fun (src, name, dst) =>
    if src == state && name == action then some dst else none

private def commutationFailure (g : Graph) (first second : String) : Option Failure := do
  let mut compared := false
  for v in g.visits do
    let some forward := (g.after v.state first).bind (fun mid => g.after mid second)
      | continue
    let some backward := (g.after v.state second).bind (fun mid => g.after mid first)
      | continue
    compared := true
    if forward != backward then
      let other : Visit := ⟨backward, v.path ++ [second, first]⟩
      return ⟨s!"other order: {other.trace}\n", some ⟨forward, v.path ++ [first, second]⟩⟩
  if g.closed && !compared then
    return ⟨"no state enables both orders", none⟩
  none

private def checkRule (g : Graph) (p : IR.Program) (functions : List IR.Function)
    (actions : List Action) (ty rule : String) : Check (Option Failure) := do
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
    if !(← matchesTag path tag record.returns) then return some ⟨record.returns.show, none⟩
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
          return some ⟨"", some ⟨dst, prev.path ++ [a, b]⟩⟩
  | "commute", [first, second] =>
    if first == second then throw bad
    for name in [first, second] do
      if !actions.any (·.name == name) then throw s!"unknown action {name}"
    return commutationFailure g first second
  | "always", [name, tag] =>
    let some f := functions.find? (·.name == name) | throw s!"invalid observer {name}"
    validateTag p f.result "$" tag
    for v in g.visits do
      if !(← matchesTag "$" tag (← call p f v.state)) then return some ⟨"", some v⟩
  | "reach", [path, tag] | "goal", [path, tag] =>
    validateTag p ty path tag
    let goals ← g.visits.filterM fun v => matchesTag path tag v.state
    if !g.closed then return none
    if goals.isEmpty then return some ⟨"target unreachable", none⟩
    if kind == "goal" then
      let backwards : TransitionSystem Result String := {
        initial := goals.map (·.state)
        next := fun s => g.edges.filterMap fun (src, a, dst) =>
          if dst == s then some (a, src) else none }
      let canFinish := backwards.explore g.visits.length
      for v in g.visits do
        if !canFinish.contains v.state then return some ⟨"no path from ", some v⟩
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
        return some ⟨"", some ⟨dst, prev.path ++ [a]⟩⟩
  | _, _ => throw bad
  return none

/-- Reconstruct the keys used by the IR test runner, including test locals. -/
private def answerKeys (p : IR.Program) (t : IR.Test) : Check (List Call) := do
  let mut env := []
  let mut keys := []
  for step in t.steps do
    match step with
    | .bind name _ _ expr =>
      let some v := IR.evalExpr p evalFuel env expr | throw s!"cannot evaluate {t.name}.{name}"
      env := (name, v) :: env
    | .answer contract op _ args _ =>
      let some values := IR.evalAllIR p env args | throw s!"cannot evaluate {t.name} answer"
      keys := keys ++ [Call.mk contract op values]
  return keys

private def coverage (p : IR.Program) (ty : String) (g : Graph)
    (functions : List IR.Function) (actions : List Action) (args : List String) :
    Check (List String) := do
  let mut lines := []
  for a in actions do
    let count := (g.edges.filter fun (_, k, _) => k == a.name).length
    lines := lines ++ [if count == 0 then s!"unused action {a.name}" else s!"action {a.name}: {count}"]
  for fn in functions do
    if fn.entry && fn.result == ty && !actions.any (·.name == fn.name) then
      lines := lines ++ [s!"unselected transition {fn.name}"]
  let mut selected := []
  let mut entries := []
  for arg in args do
    if arg.startsWith "coverage=" then
      let path := (arg.drop 9).toString
      let .choices cs ← bodyOf p (← pathType p ty path) | throw s!"{path} is not a choice"
      let mut missing := []
      for (tag, _) in cs do
        let observed ← g.visits.filterM fun v => matchesTag path tag v.state
        if observed.isEmpty then missing := missing ++ [tag]
      let label := if g.closed then "unreachable" else "unseen"
      lines := lines ++ [if missing.isEmpty then s!"covered all choices at {path}"
        else s!"{label} {path}: " ++ String.intercalate ", " missing]
    if !arg.startsWith "case=" && !arg.startsWith "probe=" then continue
    let name := (arg.splitOn "=").getLast?.getD ""
    let name := (name.splitOn ":").headD ""
    let t ← testNamed p name
    let .apply fn _ _ := t.call | throw s!"invalid call in {name}"
    entries := fn :: entries
    selected := name :: selected
    let mut calls := []
    if arg.startsWith "case=" then
      calls := (g.calls.filter (·.1 == name)).map Prod.snd
    else
      let some result := IR.runTestIR p [] [] t.steps t.call | throw s!"cannot run {name}"
      calls := result.calls
    for key in ← answerKeys p t do
      let used := if calls.contains key then "used" else "unused"
      let line := s!"answer {name}: {key.show} {used}"
      if !lines.contains line then lines := lines ++ [line]
  for t in p.tests do
    if let .apply fn _ _ := t.call then
      if entries.contains fn && !selected.contains t.name then
        lines := lines ++ [s!"unselected fixture {t.name} for {fn}"]
  return lines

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
  let mut failures : List (String × Failure) := []
  for rule in args do
    if ["step=", "case=", "when=", "coverage="].any (rule.startsWith ·) then continue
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
          failures := ("deadlock", ⟨"", some v⟩) :: failures
          break
      continue
    if let some failure ← checkRule g p functions actions seed.type rule then
      failures := (rule, failure) :: failures
  lines := lines ++ (← coverage p seed.type g functions actions args)
  let mut shortest : Option (String × Visit) := none
  for (rule, failure) in failures.reverse do
    let label := if rule == "deadlock" then rule else "failed " ++ rule
    let mut detail := failure.message
    if let some v := failure.visit then
      detail := detail ++ (← witness actions start v)
      if shortest.all (fun best => v.path.length < best.2.path.length) then
        shortest := some (rule, v)
    lines := lines ++ [label ++ ": " ++ detail]
  if let some (rule, v) := shortest then
    lines := lines ++ [s!"shortest counterexample ({v.path.length}): {rule}", v.trace]
  let failed := !failures.isEmpty
  let status := if g.closed then "closed" else "inconclusive: depth limit reached"
  return (if failed then 1 else if g.closed then 0 else 3, String.intercalate "\n" (lines ++ [status]))

end Buttermilk.ModelCheck
