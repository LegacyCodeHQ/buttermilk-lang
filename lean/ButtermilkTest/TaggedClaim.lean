import ButtermilkTest.Verification

namespace ButtermilkTest.Verification

def dialog := "type Path: string type Paths: list<Path> type Phase: waiting | done " ++
  "type Setup: (phase: Phase, paths: Paths) type Reply: accepted | refused " ++
  "type Result: closed(setup: Setup) | problem(original: Setup) " ++
  "fn resolve(c: Setup, reply: Reply): Result " ++
  "ensures result.original == c when result == problem " ++
  "ensures result.setup.phase == done when result == closed " ++
  "{ return match reply { refused => problem(original = c) " ++
  "accepted => closed(setup = (phase = done, paths = c.paths)) } } " ++
  "entry fn run(c: Setup, reply: Reply): Phase { let r: Result = resolve(c, reply) return match r { closed => r.setup.phase problem => r.original.phase } }"

#guard ids dialog == []
#guard ids (dialog.replace "original = c" "original = (phase = waiting, paths = [])") == ["K5"]
#guard ids (dialog.replace "phase = done" "phase = waiting") == ["K5"]
#guard ids (dialog.replace "result.original" "result.missing") == ["K2"]
#guard ids (dialog.replace "result == closed" "result == missing") == ["K2"]

-- A parameter on the right of the guard still denotes a whole value.
def valueGuard := "type Mode: on | off type Setting: (mode: Mode, prior: Mode) " ++
  "fn keep(other: Setting): Setting ensures result.mode == on when result == other " ++
  "{ return (mode = on, prior = other.prior) } " ++
  "entry fn run(b: Setting): Mode { let kept: Setting = keep(b) return kept.mode }"

#guard ids valueGuard == []
#guard ids (valueGuard.replace "mode = on" "mode = off") == ["K5"]
#guard ids (dialog.replace "result.original == c" "result.original == reply") == ["K2"]
#guard ids (dialog.replace "result.original == c" "result.setup == c") == ["K2"]

end ButtermilkTest.Verification
