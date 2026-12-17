import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Evaluating

What each value of a checked file is (notebook: targets/typescript), printed as the
generated program prints it.
-/

namespace ButtermilkTest.Eval

open Buttermilk ButtermilkText

/-- What a file's values are, printed one per line, when it reads and checks. -/
def evaluates (text : String) : String :=
  match parseProgram text with
  | .ok file => if (ruleErrors file).isEmpty then evaluateText file else "not valid"
  | .error _ => "not read"

def meters := "type Meters: int\nop Meters: +, -\n"
def point := "type Point: (x: Meters, y: Meters)\nop Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)\n"

-- Numbers, sums and differences, read left to right.
#guard evaluates (meters ++ "let a: Meters = 3\nlet b: Meters = a + 4\nlet c: Meters = b - a - 1") ==
  "a = 3\nb = 7\nc = 3\n"
-- A value used before it is declared.
#guard evaluates (meters ++ "let total: Meters = a + b\nlet a: Meters = 3\nlet b: Meters = 4") ==
  "total = 7\na = 3\nb = 4\n"
-- Parts, a defined operation, and following parts.
#guard evaluates (meters ++ point ++
    "let a: Meters = 3\nlet m: Point = (x = a, y = 1) + (x = 2, y = 2)\nlet w: Meters = m.y + 1") ==
  "a = 3\nm = (x = 5, y = 3)\nw = 4\n"
-- Choices, alone and with parts, and nested parts.
#guard evaluates (meters ++
    "type Shape: circle(radius: Meters) | dot\nlet s: Shape = circle(radius = 5)\nlet d: Shape = dot") ==
  "s = circle(radius = 5)\nd = dot\n"
#guard evaluates (meters ++ point ++ "type Line: (start: Point, end: Point)\n" ++
    "let l: Line = (start = (x = 0, y = 1), end = (x = 2, y = 3))\nlet e: Meters = l.end.x") ==
  "l = (start = (x = 0, y = 1), end = (x = 2, y = 3))\ne = 2\n"
-- An operation's result using a top-level value.
#guard evaluates (meters ++ "type Point: (x: Meters, y: Meters)\n" ++
    "op Point: + (p, q) = (x = p.x + one, y = q.y)\nlet one: Meters = 1\n" ++
    "let m: Point = (x = 4, y = 4) + (x = 0, y = 9)") ==
  "one = 1\nm = (x = 5, y = 9)\n"
-- Whole numbers: no range yet, as TypeScript gives.
#guard evaluates (meters ++ "let a: Meters = 3 - 5") == "a = -2\n"

end ButtermilkTest.Eval
