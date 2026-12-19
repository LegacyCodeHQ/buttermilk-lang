import ButtermilkText.Command

namespace ButtermilkTest.Multiplication

open Buttermilk ButtermilkText

private def source : String :=
  "type Count: long\nop Count: +, /, *\nentry fn product(a: Count, b: Count): Count { return a * b }\n" ++
  "entry fn precedence(a: Count): Count { return a + 12 / 3 * 2 }\n" ++
  "test multiplies { product(-7, 6) }\ntest wraps { product(4294967296, 4294967296) }\n" ++
  "test groups { precedence(8) }\n"

#guard (checkCommand "multiplication.bm" source).exit == 0
-- A type with a range grants no `*`, which could leave the range (O2).
#guard (checkCommand "minutes.bm" "type Minute: int in 0..<60\nop Minute: *\n").stderr.startsWith "error[O2]"
-- `*` takes the short form, as `/` does.
#guard (checkCommand "points.bm"
  "type M: int\ntype P: (x: M)\nop P: * (p, q) = (x = p.x)\n").stderr.startsWith "error[O2]"

#guard match parseProgram source with
  | .ok file =>
    let results := IR.runTestsIR (IR.lowerSource "multiplication.bm" file)
    (results.map fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns -42", some "  returns 0", some "  returns 16"]
  | .error _ => false

end ButtermilkTest.Multiplication
