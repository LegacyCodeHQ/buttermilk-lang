import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Operations

`op` lines, names, parts of names, and `+` and `-` (notebook: reference/operations):
what reads, what the checker accepts, the errors O1–O9 and P12–P16, and the layout.
-/

namespace ButtermilkTest.Operations

open Buttermilk ButtermilkText

/-- The IDs of the checker's errors, or the reading error's. -/
def checks (text : String) : List ErrorId :=
  match parseProgram text with
  | .ok file => (ruleErrors file).map (·.id)
  | .error e => [e.id]

/-- The checker's errors, each an ID, a line and column, and what was found. -/
def errors (text : String) : List (ErrorId × Nat × Nat × Found) :=
  match parseProgram text with
  | .ok file => (ruleErrors file).map fun e => (e.id, e.position.line, e.position.column, e.found)
  | .error e => [(e.id, e.position.line, e.position.column, e.found)]

/-- The checker's first error, printed. -/
def firstError (text : String) : String :=
  match parseProgram text with
  | .ok file => ((ruleErrors file).head?.map Error.render).getD ""
  | .error e => e.render

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def meters := "type Meters: int\nop Meters: +, -\n"
def point := "type Point: (x: Meters, y: Meters)\n"
def pointPlus := "op Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)\n"

-- Accepted: the short form, sums, differences, literals, chains and parts.
#guard checks (meters ++ "let a: Meters = 3\nlet b: Meters = 4\nlet total: Meters = a + b") == []
#guard checks (meters ++ "let a: Meters = 3\nlet b: Meters = a + 1 - a") == []
#guard checks (meters ++ point ++ pointPlus ++
  "let origin: Point = (x = 0, y = 0)\nlet moved: Point = origin + origin\nlet w: Meters = moved.x") == []
-- Accepted: a value named before it is declared.
#guard checks (meters ++ "let total: Meters = a + b\nlet a: Meters = 3\nlet b: Meters = 4") == []
-- Accepted: an `op` line before its type.
#guard checks ("op Meters: +\ntype Meters: int\nlet a: Meters = 1 + 2") == []
-- Accepted: a name alone that is a tag of the type.
#guard checks "type Light: on | off\nlet l: Light = on" == []
-- Accepted: an `op` body using a top-level value.
#guard checks (meters ++ point ++ "op Point: + (p, q) = (x = p.x + one, y = q.y)\nlet one: Meters = 1") == []
-- Accepted: parts at any depth.
#guard checks (meters ++ point ++ "type Line: (start: Point, end: Point)\n" ++
  "let l: Line = (start = (x = 0, y = 1), end = (x = 2, y = 3))\nlet y: Meters = l.end.y + 1") == []

-- O1: an `op` line for a type that is not declared, at the type.
#guard errors "op Kelvin: +" == [(.O1, 1, 4, .text "Kelvin")]
-- O2: the short form for a type with parts, the defined form for a primitive-backed
-- type, and any operator but `==` and `!=` for a type with choices.
#guard errors (meters ++ point ++ "op Point: +") == [(.O2, 4, 4, .text "Point")]
#guard errors ("type Meters: int\nop Meters: + (a, b) = a") == [(.O2, 2, 4, .text "Meters")]
#guard errors "type Light: on | off\nop Light: +" == [(.O2, 2, 11, .text "+")]
-- O3: an operation declared twice, at the second.
#guard errors "type Meters: int\nop Meters: +, +" == [(.O3, 2, 15, .text "+")]
#guard errors (meters ++ point ++ pointPlus ++ "op Point: + (a, b) = a") ==
  [(.O3, 5, 11, .text "+")]
-- O4: `+` on a type that does not declare it, at the `+`.
#guard errors "type Meters: int\nlet a: Meters = 1\nlet b: Meters = a + a" ==
  [(.O4, 3, 19, .text "+")]
#guard errors "type Meters: int\nop Meters: +\nlet a: Meters = 1\nlet b: Meters = a - a" ==
  [(.O4, 4, 19, .text "-")]
-- O5: parameters that are the same, or badly formed.
#guard checks (meters ++ point ++ "op Point: + (p, p) = p") == [.O5]
#guard checks (meters ++ point ++ "op Point: + (P, q) = q") == [.O5]
-- A parameter may hide a top-level value of the same name.
#guard checks (meters ++ point ++ pointPlus ++ "let p: Point = (x = 0, y = 0)") == []
-- O6: a name that is no declared value.
#guard errors (meters ++ "let a: Meters = c + 1") == [(.O6, 3, 17, .text "c")]
-- O7: a part the type does not have, or a part of a type without parts.
#guard errors (meters ++ point ++ "let o: Point = (x = 0, y = 0)\nlet w: Meters = o.z") ==
  [(.O7, 5, 19, .text "z")]
#guard errors (meters ++ "let a: Meters = 1\nlet b: Meters = a.x") == [(.O7, 4, 19, .text "x")]
-- O8: a value that depends on itself, directly or through others, once per loop.
#guard errors (meters ++ "let a: Meters = a + 1") == [(.O8, 3, 5, .text "a")]
#guard errors (meters ++ "let a: Meters = b + 1\nlet b: Meters = a + 1") == [(.O8, 3, 5, .text "a")]
#guard checks (meters ++ "let c: Meters = a\nlet a: Meters = b\nlet b: Meters = a") == [.O8]
-- O8: an operation that depends on itself.
#guard checks (meters ++ point ++ "op Point: + (p, q) = p + q") == [.O8]
-- O8: through an operation's use of a top-level value.
#guard checks (meters ++ point ++
  "op Point: + (p, q) = (x = o.x, y = q.y)\nlet o: Point = (x = 0, y = 0) + (x = 1, y = 1)") == [.O8]
-- O9: a name or part of another type.
#guard errors ("type Celsius: int\n" ++ meters ++ "let c: Celsius = 3\nlet m: Meters = c") ==
  [(.O9, 5, 17, .text "c")]
#guard errors (meters ++ point ++ "let o: Point = (x = 0, y = 0)\nlet p: Point = o.x") ==
  [(.O9, 5, 16, .text "o.x")]
-- V5: a literal in a sum still fits its type; a name alone that is no tag.
#guard checks (meters ++ "let a: Meters = 1 + 2147483648") == [.V5]
#guard checks "type Light: on | off\nlet l: Light = dim" == [.V5]
-- V3: a tag with parts, written alone.
#guard checks (meters ++ "type Shape: circle(radius: Meters) | dot\nlet s: Shape = circle") == [.V3]

-- The messages.
#guard firstError (meters ++ "let a: Meters = b + 1\nlet b: Meters = a + 1") ==
  "error[O8]: `a` depends on itself: a → b → a\n  at 3:5\n  found: `a`\n" ++
  "  write: break the loop, so that one of these does not depend on the others"
#guard firstError "type Meters: int\nlet a: Meters = 1\nlet b: Meters = a + a" ==
  "error[O4]: `Meters` does not declare `+`\n  at 3:19\n  found: `+`\n  write: add `op Meters: +`"
#guard firstError ("type Celsius: int\n" ++ meters ++ "let c: Celsius = 3\nlet m: Meters = c") ==
  "error[O9]: `c` has type `Celsius`, but `Meters` is expected here\n  at 5:17\n  found: `c`\n" ++
  "  write: a value of type `Meters`"

-- Reading errors.
#guard errors "op Meters:" == [(.P12, 1, 11, .endOfFile)]
#guard errors "op Meters: +," == [(.P12, 1, 14, .endOfFile)]
#guard errors "op Meters: % " == [(.P12, 1, 12, .text "%")]
#guard errors "op Point: + (p q) = p" == [(.P14, 1, 16, .text "q")]
#guard errors "op Point: + (p, q) p" == [(.P15, 1, 20, .text "p")]
#guard errors "op Point: + (, q) = p" == [(.P13, 1, 14, .text ",")]
#guard errors "let a: Meters = p." == [(.P16, 1, 19, .endOfFile)]
#guard errors "let a: Meters = a +" == [(.P6, 1, 20, .endOfFile)]
#guard errors "let a: Meters = - a" == [(.P6, 1, 19, .text "a")]
#guard checks (meters ++ "let a: Meters = -1\nlet b: Meters = a - -1") == []
#guard errors "let op: Meters = 1" == [(.P11, 1, 5, .text "op")]

-- The layout: single spaces around `+` and `-`, none around `.`.
#guard formatsAs "op   Meters:+,-" "op Meters: +, -\n"
#guard formatsAs "op Point:+(p,q)=(x=p . x+q.x,y=p.y-q.y)"
  "op Point: + (p, q) = (x = p.x + q.x, y = p.y - q.y)\n"
#guard formatsAs "let a: Meters=b+1 -c\nlet d: Meters = l.start.x"
  "let a: Meters = b + 1 - c\nlet d: Meters = l.start.x\n"

end ButtermilkTest.Operations
