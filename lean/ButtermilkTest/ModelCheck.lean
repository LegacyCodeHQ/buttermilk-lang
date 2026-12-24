import Buttermilk.ModelCheck
import ButtermilkText

namespace ButtermilkTest.ModelCheck
open Buttermilk ButtermilkText

private def source := "type Screen: start | middle | done | hidden
let initial: Screen = start
entry fn advance(s: Screen): Screen {
  return match s {
    start => middle
    middle => done
    done => done
    hidden => hidden
  }
}
entry fn reset(s: Screen): Screen {
  let current: Screen = identity(s)
  return match current {
    start => initial
    middle => initial
    done => initial
    hidden => initial
  }
}
fn identity(s: Screen): Screen {
  return s
}
"

private def check (depth : Nat) (args : List String) : Nat × String :=
  match readProgram source [] with
  | .error _ => (99, "parse")
  | .ok p =>
    if !p.errors.isEmpty then (98, renderAll p.errors)
    else match ModelCheck.run p.forIR "initial" depth args with
      | .error e => (2, e)
      | .ok report => report

#guard (check 2 ["goal=$:done", "only=$:done:advance"]).1 == 0
#guard (check 1 ["reach=$:done"]).1 == 3
#guard (check 2 ["reach=$:hidden"]).1 == 1
#guard (check 2 ["sticky=$:done"]).2.contains "advance -> advance -> reset"
#guard (check 2 ["always=identity:start"]).1 == 1
#guard (check 0 ["step=reset", "goal=$:done"]).1 == 1
#guard (check 2 ["step=missing"]).1 == 2
#guard (check 2 ["step=advance", "sticky=$:done"]).1 == 0
#guard (check 2 ["keep=advance:$"]).1 == 1
#guard (check 2 ["sticky=$:typo"]).1 == 2
#guard (check 2 ["only=$:done:reset"]).1 == 1
#guard (check 0 ["step=reset", "keep=reset:missing"]).1 == 2
#guard (check 2 ["step=identity", "always=identity:start"]).1 == 0
#guard (check 2 ["step=advance", "goal=$:start"]).2.contains "no path from initial -> advance"
#guard (check 0 ["always=identity:done"]).1 == 1

private def recordSource := "type Step: first | last
type Stage: here(step: Step) | finished
type Settings: (stage: Stage, pref: Step)
let original: Settings = (stage = here(step = first), pref = last)
entry fn visible(s: Settings): Step {
  let current: Stage = s.stage
  return match current {
    here => current.step
    finished => last
  }
}
entry fn next(s: Settings): Settings {
  return (stage = finished, pref = s.pref)
}
entry fn restart(s: Settings): Settings {
  return (stage = original.stage, pref = s.pref)
}
"

private def recordCheck (args : List String) : Nat :=
  match readProgram recordSource [] with
  | .error _ => 99
  | .ok p =>
    if !p.errors.isEmpty then 98
    else match ModelCheck.run p.forIR "original" 1 args with
      | .error _ => 2
      | .ok report => report.1

#guard recordCheck ["keep=restart:pref", "reach=stage.step:first", "goal=stage:finished"] == 0
#guard recordCheck ["sticky=stage:finished"] == 1
#guard recordCheck ["keep=next:stage"] == 1
#guard recordCheck ["reach=stage.step:last"] == 1
#guard recordCheck ["reach=stage.step:missing"] == 2

#guard recordCheck ["step=visible"] == 2
#guard recordCheck ["always=visible:first"] == 1

#guard (check 2 ["deadlock", "when=advance:$:start", "step=advance"]).1 == 1
#guard (check 2 ["deadlock", "when=advance:$:start", "step=advance", "terminal=$:middle"]).1 == 0
#guard (check 0 ["deadlock"]).1 == 3
#guard (check 2 ["pair=advance:reset:$"]).1 == 1
#guard (check 2 ["pair=advance:reset:$"]).2.contains "advance -> advance -> reset"
-- Delivering two actions in either order must yield the same complete state.
#guard (check 2 ["step=advance", "step=identity", "commute=advance:identity"]).1 == 0
#guard (check 2 ["commute=advance:reset"]).1 == 1
#guard (check 2 ["commute=advance:reset"]).2.contains "initial -> advance -> reset = start"
#guard (check 2 ["commute=advance:reset"]).2.contains "initial -> reset -> advance = middle"
#guard (check 2 ["commute=advance:missing"]).1 == 2
#guard (check 2 ["commute=advance:advance"]).1 == 2
#guard (check 2 ["when=reset:$:hidden", "commute=advance:reset"]).1 == 1
#guard (check 2 ["when=reset:$:hidden", "commute=advance:reset"]).2.contains
  "no state enables both orders"
#guard (check 0 ["commute=advance:reset"]).1 == 3

#guard (check 2 ["replay=advance,reset"]).2.contains "replay=advance,reset"
#guard (check 2 ["when=advance:$:middle", "replay=advance"]).1 == 2

private def externalSource := "type Screen: start | done
type Choice: allow | deny
let initial: Screen = start
entry fn begin(): Screen {
  return initial
}
platform Service {
  fn check(choice: Choice): Choice
}
entry fn move(s: Screen, input: Choice): Screen needs { Service } {
  let answer: Choice = Service.check(input)
  return match answer {
    allow => done
    deny => s
  }
}
test accepted {
  Service.check(allow) returns allow
  move(initial, allow)
}
test refused {
  Service.check(deny) returns deny
  move(initial, deny)
}
"

private def scenario (extra : List String) : Nat × String :=
  match readProgram externalSource [] with
  | .error e => (99, renderAll e)
  | .ok p =>
    if !p.errors.isEmpty then (98, renderAll p.errors)
    else match ModelCheck.run p.forIR "initial" 1 (["case=accepted:$", "case=refused:$"] ++ extra) with
      | .error e => (2, e)
      | .ok report => report

#guard (scenario ["reach=$:done", "keep=refused:$", "deadlock"]).1 == 0
#guard (scenario ["case=missing:$"]).1 == 2
#guard (scenario ["probe=accepted:$:start"]).1 == 1
#guard (scenario ["replay=accepted,refused"]).2.contains "Service.check(deny)"
#guard (scenario ["pair=refused:accepted:$"]).1 == 1

#guard (scenario ["keep=accepted:$"]).2.contains "Service.check(allow)"
#guard (scenario ["keep=accepted:$"]).2.contains "replay=accepted"
#guard (scenario ["case=accepted:$"]).1 == 2
#guard (scenario ["terminal=$:done"]).1 == 2
#guard (scenario ["probe=accepted:$:allow"]).1 == 2
#guard (scenario ["when=refused:$:done", "replay=refused"]).1 == 2
#guard (check 2 ["coverage=$"]).2.contains "unreachable $: hidden"
#guard (check 1 ["coverage=$"]).2.contains "unseen $: done, hidden"
#guard (check 2 ["step=advance"]).2.contains "unselected transition reset"
#guard (check 2 ["when=reset:$:hidden"]).2.contains "unused action reset"
#guard (check 2 ["sticky=$:done", "keep=advance:$"]).2.contains
  "shortest counterexample (1): keep=advance:$"
#guard (check 2 ["sticky=$:done", "always=identity:done"]).2.contains
  "shortest counterexample (0): always=identity:done"
#guard (scenario ["when=refused:$:start"]).2.contains "answer refused: Service.check(deny) used"
#guard (scenario ["when=refused:$:start"]).2.contains "action refused: 1"
#guard (scenario ["when=refused:$:done", "when=accepted:$:done"]).2.contains
  "answer refused: Service.check(deny) unused"
#guard (check 2 ["reach=$:hidden", "sticky=$:done"]).2.contains
  "shortest counterexample (3): sticky=$:done"
end ButtermilkTest.ModelCheck
