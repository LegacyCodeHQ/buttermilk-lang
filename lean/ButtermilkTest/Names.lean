import ButtermilkText
import Buttermilk

/-!
# Names and what they refer to

For the name at a line and column, every place that refers to the same declaration,
the declaration included (notebook: reference/editors).
-/

namespace ButtermilkTest.Names

open Buttermilk ButtermilkText

/-- The places, as line and column, that refer to what the name at this line and
column refers to. Nothing when the text cannot be read. -/
def related (text : String) (line column : Nat) : List (Nat × Nat) :=
  match parse text with
  | .ok file => (file.related ⟨line, column⟩).map fun p => (p.line, p.column)
  | .error _ => []

-- A type: its declaration and every use, from any of them.
def types := "type Meters: int\ntype Point: (x: Meters, y: Meters)\nlet o: Point = (x = 0, y = 0)"
#guard related types 1 6 == [(1, 6), (2, 17), (2, 28)]
#guard related types 2 28 == [(1, 6), (2, 17), (2, 28)]
#guard related types 3 8 == [(2, 6), (3, 8)]
-- Within a name, not only at its start.
#guard related types 3 11 == [(2, 6), (3, 8)]

-- A part given in a value is the part its type declares.
#guard related types 3 17 == [(2, 14), (3, 17)]
#guard related types 3 24 == [(2, 25), (3, 24)]

-- A tag alone, and a tag with parts, are the choice they name.
def tags := "type Light: on | off\nlet l: Light = on\nlet m: Light = off"
#guard related tags 2 16 == [(1, 13), (2, 16)]
#guard related tags 1 18 == [(1, 18), (3, 16)]
def shapes := "type M: int\ntype S: c(r: M) | d\nlet s: S = c(r = 1)"
#guard related shapes 3 12 == [(2, 9), (3, 12)]
#guard related shapes 3 14 == [(2, 11), (3, 14)]

-- In an operation: its parameters, and the parts that follow them.
def ops := "type M: int\ntype P: (x: M)\nop P: + (p, q) = (x = p.x + q.x)"
#guard related ops 3 23 == [(3, 10), (3, 23)]
#guard related ops 3 29 == [(3, 13), (3, 29)]
#guard related ops 3 25 == [(2, 10), (3, 19), (3, 25), (3, 31)]
#guard related ops 3 4 == [(2, 6), (3, 4)]

-- A parameter hides a value with its name.
def hidden := "type M: int\nlet p: M = 1\nop M: + (p, q) = p"
#guard related hidden 3 18 == [(3, 10), (3, 18)]
#guard related hidden 2 5 == [(2, 5)]

-- In `main`: a value declared before, and a value of `main`'s own.
def steps :=
  "type M: int\nlet t: M = 1\nfn main(): ExitCode needs { Console } {\n  let a: M = t + 1\n" ++
  "  Console.print(a)\n  return 0\n}"
#guard related steps 4 14 == [(2, 5), (4, 14)]
#guard related steps 5 17 == [(4, 7), (5, 17)]
#guard related steps 4 10 == [(1, 6), (2, 8), (4, 10)]

-- No declaration in the file: a primitive, a built-in type, a service, its
-- operation, and a name nothing declares.
#guard related types 1 14 == []
#guard related steps 3 12 == []
#guard related steps 5 3 == []
#guard related steps 5 11 == []
#guard related "type M: int\nlet a: M = zz" 2 12 == []

-- Off any name, and in text that cannot be read: nothing.
#guard related types 1 12 == []
#guard related "type M:" 1 6 == []

end ButtermilkTest.Names
