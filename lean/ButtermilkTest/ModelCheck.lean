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

end ButtermilkTest.ModelCheck
