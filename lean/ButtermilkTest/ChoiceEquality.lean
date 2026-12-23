import ButtermilkText.Program

/-!
# `==` and `!=` with a choice

Which comparisons are allowed and what each refused one says. What they give is the
conformance example `choice_equality.bm`, which every target runs (notebook:
reference/operations#comparing-with-a-choice).
-/

namespace ButtermilkTest.ChoiceEquality

open Buttermilk ButtermilkText

/-- The errors as the author sees them. -/
private def errors (text : String) : List (ErrorId × Found) :=
  match readProgram text [] with
  | .ok program => program.errors.map fun e => (e.id, e.found)
  | .error errors => errors.map fun e => (e.id, e.found)

private def program (ops comparison : String) : String :=
  "type Day: int\ntype State: todo | done | blocked(on: Day)\n" ++ ops ++
  "entry fn run(state: State, other: State): Day {\n" ++
  "  let first: Day = match state { todo => 1 done => 2 blocked => state.on }\n" ++
  "  let second: Day = match other { todo => 1 done => 2 blocked => other.on }\n" ++
  "  return if " ++ comparison ++ " { first } else { second }\n}\n"

#guard errors (program "op State: ==\n" "state == done") == []
#guard errors (program "op State: ==\n" "done == state") == []
#guard errors (program "op State: !=\n" "state != todo") == []
#guard errors (program "op State: ==, !=\n" "state == done or other != todo") == []

-- Each operator is granted on its own, and only these two.
#guard errors (program "" "state == done") == [(.O4, .text "==")]
#guard (errors (program "op State: ==\n" "state != done")).contains (.O4, .text "!=")
#guard (errors (program "op State: <\n" "state == done")).contains (.O2, .text "<")
#guard (errors (program "op State: + (a, b) = a\n" "state == done")).any (·.1 == .O2)
#guard (errors (program "op State: ==\n" "state < done")).contains (.IF1, .text "<")

-- One side is a choice without parts.
#guard (errors (program "op State: ==\n" "state == other")).contains (.IF1, .text "==")
#guard (errors (program "op State: ==\n" "state == blocked")).contains (.IF1, .text "==")
#guard (errors (program "op State: ==\n" "state == blocked(on = 1)")).contains (.IF1, .text "==")
#guard (errors (program "op State: ==\n" "todo == done")).any (·.1 == .IF1)

-- A word that is no choice of the type, and a value of another type.
#guard errors (program "op State: ==\n" "state == finished") == [(.V5, .text "finished")]
#guard (errors (program "op State: ==\n" "first == done")).any (·.1 != .U5)

-- Comparing with a choice does not make it, so a choice nothing makes is still unused.
#guard (errors ("type Day: int\ntype State: todo | done\nop State: ==\n" ++
  "let start: State = todo\n" ++
  "entry fn run(): Day { return if start == done { 1 } else { 2 } }\n")) == [(.U2, .text "done")]

-- The platform can be the one that makes a choice: a comparison only looks for it.
#guard errors ("platform Web {\n  in type Reply: missing | found\n}\nop Reply: ==\ntype Day: int\n" ++
  "entry fn run(reply: Reply): Day { return if reply == missing { 1 } else { 2 } }\n") == []

-- Equal tags are equal values where one side has no parts.
#guard Op.equal.test (.tag "done" []) (.tag "done" [])
#guard !Op.equal.test (.tag "blocked" [("on", .number 1)]) (.tag "done" [])
#guard Op.notEqual.test (.tag "blocked" [("on", .number 1)]) (.tag "done" [])

end ButtermilkTest.ChoiceEquality
