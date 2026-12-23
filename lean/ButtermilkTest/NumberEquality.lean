import ButtermilkText.Command
import Buttermilk.Verification

/-!
# `==` and `!=` on numbers

Which types grant them and what they refuse. What they give is the conformance
example `number_equality.bm`, which every target runs (notebook:
reference/operations#comparisons-and-conditionals).
-/

namespace ButtermilkTest.NumberEquality

open Buttermilk ButtermilkText

private def program (type op comparison : String) : String :=
  s!"type N: {type}\nop N: {op}\nentry fn run(a: N, b: N): N " ++ "{ return if " ++ comparison ++ " { a } else { b } }\n"

private def errors (text : String) : List ErrorId :=
  match parseProgram text with
  | .ok file => (check file).map (·.id)
  | .error e => [e.id]

#guard ["int", "long", "string", "int in 0..<60"].all fun type =>
  ["==", "!="].all fun op => errors (program type op ("a " ++ op ++ " b")) == []

-- Each operator is still granted on its own.
#guard errors (program "int" "==" "a != b") == [.O4, .U5]
#guard errors (program "long" "!=" "a == b") == [.O4, .U5]
-- A number is not compared with text, nor with a number of another type.
#guard errors (program "int" "==" "a == \"1\"") != []
#guard (errors ("type M: int\n" ++ (program "int" "==" "a == b").replace "b: N): N" "b: M): N")).contains .O9
-- Text still has no order.
#guard (errors (program "string" "<" "a < b")).contains .O2

-- Being equal to a number gives the verifier no bound yet: the call is refused,
-- never trusted.
#guard (match parseProgram ("type N: int\nop N: ==\nfn positive(n: N): N requires n > 0 { return n }\n" ++
    "entry fn run(a: N): N { return if a == 1 { positive(a) } else { 1 } }\n") with
  | .ok file => (verify file).map (·.id) == [.K4]
  | .error _ => false)

end ButtermilkTest.NumberEquality
