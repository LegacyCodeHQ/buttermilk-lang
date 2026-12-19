import ButtermilkText.Command

namespace ButtermilkTest.BranchBounds

open Buttermilk ButtermilkText

private def retry : String := include_str "../../targets/conformance/examples/guarded_retry.bm"

#guard (checkCommand "guarded_retry.bm" retry).exit == 0
#guard (checkCommand "guarded_retry.bm"
  (retry.replace "  } else {\n    outsideRange" "  } else {\n    scheduled(at = retryAfterSecondFailure(now))")).stderr.startsWith "error[K4]"
#guard (checkCommand "guarded_retry.bm"
  (retry.replace "now <= 9223372036854775777 {" "9223372036854775777 >= now {" |>.replace "+, <=" "+, >=")).exit == 0

#guard match parseProgram retry with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "guarded_retry.bm" file)
    (traces.map fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns scheduled(at = 130)", some "  returns scheduled(at = 9223372036854775807)",
        some "  returns outsideRange", some "  returns 130"]
  | .error _ => false

private def clamp : String :=
  "type Amount: int\nop Amount: >\n" ++
  "fn clamp(amount: Amount): Amount ensures result <= 8 { return if amount > 8 { 8 } else { amount } }\n" ++
  "entry fn run(): Amount { return clamp(100) }\n"

#guard (checkCommand "clamp.bm" clamp).exit == 0
#guard (checkCommand "clamp.bm" (clamp.replace "if amount > 8" "if amount > 9")).stderr.startsWith "error[K5]"

private def nested : String :=
  "type Amount: int\nop Amount: <, >=\n" ++
  "fn bounded(amount: Amount): Amount requires amount > 0 { return amount }\n" ++
  "entry fn run(amount: Amount): Amount {\n" ++
  "  return if amount < 0 { 0 } else if amount >= 1 { bounded(amount) } else { 0 }\n}\n"

#guard (checkCommand "nested.bm" nested).exit == 0
#guard (checkCommand "nested.bm" (nested.replace "amount >= 1" "amount >= 0")).stderr.startsWith "error[K4]"

private def pureGuard : String :=
  "type Amount: int\nop Amount: >\n" ++
  "fn positive(amount: Amount): Amount requires amount > 0 { return amount }\n" ++
  "fn guarded(amount: Amount): Amount { return if amount > 0 { positive(amount) } else { 0 } }\n" ++
  "entry fn run(amount: Amount): Amount { return guarded(amount) }\n"

#guard (checkCommand "pure_guard.bm" pureGuard).exit == 0
#guard (checkCommand "pure_guard.bm" (pureGuard.replace "else { 0 }" "else { positive(amount) }")).stderr.startsWith "error[K4]"

private def noLeak : String :=
  "type Amount: int\nop Amount: >\n" ++
  "fn positive(amount: Amount): Amount requires amount > 0 { return amount }\n" ++
  "entry fn run(amount: Amount): Amount {\n" ++
  "  let clamped: Amount = if amount > 0 { positive(amount) } else { 0 }\n" ++
  "  let unchecked: Amount = positive(amount)\n" ++
  "  return if unchecked > clamped { unchecked } else { clamped }\n}\n"

#guard (checkCommand "no_leak.bm" noLeak).stderr.startsWith "error[K4]"

end ButtermilkTest.BranchBounds
