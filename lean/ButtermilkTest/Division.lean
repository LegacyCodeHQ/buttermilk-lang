import ButtermilkText.Command

namespace ButtermilkTest.Division

open Buttermilk ButtermilkText

private def source : String :=
  "type Count: long\nop Count: +, /\nentry fn quotient(a: Count, b: Count): Count { return a / b }\n" ++
  "entry fn precedence(a: Count): Count { return a + 12 / 3 / 2 }\n" ++
  "test truncates { quotient(-5, 2) }\ntest wraps { quotient(-9223372036854775808, -1) }\n" ++
  "test groups { precedence(8) }\ntest traps { quotient(1, 0) }\n"

#guard (checkCommand "division.bm" source).exit == 0
#guard (checkCommand "division.bm" (source.replace "a / b" "a / 0")).stderr.startsWith "error[O11]"
#guard (checkCommand "division.bm" (source.replace "return a / b" "let zero: Count = 1 + -1 return a / zero + b")).stderr.startsWith "error[O11]"

#guard match parseProgram source with
  | .ok file =>
    let results := IR.runTestsIR (IR.lowerSource "division.bm" file)
    (results.map fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns -2", some "  returns -9223372036854775808", some "  returns 10", none]
  | .error _ => false

end ButtermilkTest.Division
