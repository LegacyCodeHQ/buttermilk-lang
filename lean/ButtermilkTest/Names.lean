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
  match parseProgram text with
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
-- Alone, a tag of the expected type is the tag, even when a value has its name.
def tagFirst := "type Light: on | off\nlet on: Light = off\nlet m: Light = on"
#guard related tagFirst 3 16 == [(1, 13), (3, 16)]
def shapes := "type M: int\ntype S: c(r: M) | d\nlet s: S = c(r = 1)"
#guard related shapes 3 12 == [(2, 9), (3, 12)]
#guard related shapes 3 14 == [(2, 11), (3, 14)]

-- In an operation: its parameters, and the parts that follow them.
def ops := "type M: int\ntype P: (x: M)\nop P: + (p, q) = (x = p.x + q.x)"
#guard related ops 3 23 == [(3, 10), (3, 23)]
#guard related ops 3 29 == [(3, 13), (3, 29)]
#guard related ops 3 25 == [(2, 10), (3, 19), (3, 25), (3, 31)]
#guard related ops 3 4 == [(2, 6), (3, 4)]

-- An operation: the first `op` line that declares it for the type, from any use.
def opsUsed := "type M: int\nop M: +, -\nlet a: M = 1 + 2 - 3 + 4"
#guard related opsUsed 3 14 == [(2, 7), (3, 14), (3, 22)]
#guard related opsUsed 2 10 == [(2, 10), (3, 18)]
-- `p.x + q.x` is an `M`, and no `op` line declares `+` for `M`.
#guard related ops 3 27 == []
#guard related ops 3 7 == [(3, 7)]

-- A parameter hides a value with its name.
def hidden := "type M: int\nlet p: M = 1\nop M: + (p, q) = p"
#guard related hidden 3 18 == [(3, 10), (3, 18)]
#guard related hidden 2 5 == [(2, 5)]

-- In `main`: a value declared before, and a value of `main`'s own.
def steps :=
  "type M: int\nlet t: M = 1\nentry fn main(): ExitCode needs { Console } {\n  let a: M = t + 1\n" ++
  "  Console.print(a)\n  return 0\n}" ++ "\nplatform Console {\n  fn print(value: any): unit\n}" ++
  "\nplatform Process {\n  out type ExitCode: int\n}"
#guard related steps 4 14 == [(2, 5), (4, 14)]
#guard related steps 5 17 == [(4, 7), (5, 17)]
#guard related steps 4 10 == [(1, 6), (2, 8), (4, 10)]

-- A primitive: every use, with no line declaring it. A platform's type: its
-- declaration in the platform, and every use.
#guard related types 1 14 == [(1, 14)]
#guard related steps 3 18 == [(3, 18), (12, 12)]
-- A contract: its declaration, every need and every call.
#guard related steps 5 3 == [(3, 35), (5, 3), (8, 10)]
#guard related steps 3 35 == [(3, 35), (5, 3), (8, 10)]

-- A contract's operation: its declaration, and every call to it.
#guard related steps 5 11 == [(5, 11), (9, 6)]

-- Nothing for a number, or a name nothing declares.
#guard related steps 6 10 == []
#guard related "type M: int\nlet a: M = zz" 2 12 == []

-- Off any name, and in text that cannot be read: nothing.
#guard related types 1 12 == []
#guard related "type M:" 1 6 == []

/-- The type of the value at a line and column, `""` when what is there is not a
value, and nothing off a name or number. -/
def typeAt (text : String) (line column : Nat) : Option String :=
  match parseProgram text with
  | .ok file => (file.occurrenceAt? ⟨line, column⟩).map (·.type)
  | .error _ => none

-- A number has the type expected where it is written; `return 0`, `ExitCode`.
#guard typeAt steps 6 10 == some "ExitCode"
#guard typeAt steps 4 18 == some "M"
#guard typeAt types 3 21 == some "Meters"
-- Text too, over all it is written as, its quotes and escapes included.
def texts := "type B: string\nlet a: B = \"say \\\"hi\\\"\\n\""
#guard typeAt texts 2 12 == some "B"
#guard typeAt texts 2 25 == some "B"
#guard typeAt texts 2 26 == none
-- A number where any type may be written is not listed.
#guard typeAt "entry fn main(): ExitCode needs { Console } {\n  Console.print(1)\n  return 0\n}" 2 17 == none

-- Values, parameters, parts and tags: the type they have.
#guard typeAt steps 4 7 == some "M"
#guard typeAt steps 4 14 == some "M"
#guard typeAt ops 3 23 == some "P"
#guard typeAt ops 3 25 == some "M"
#guard typeAt types 3 17 == some "Meters"
#guard typeAt types 2 14 == some "Meters"
#guard typeAt tags 2 16 == some "Light"
#guard typeAt tags 1 18 == some "Light"
#guard typeAt shapes 3 12 == some "S"

-- A type, a built-in type and a contract are not values.
#guard typeAt types 1 6 == some ""
#guard typeAt steps 3 18 == some ""
#guard typeAt steps 3 35 == some ""

/-- Where the declaration of the type of what is at a line and column is. -/
def typeDeclAt (text : String) (line column : Nat) : Option (Nat × Nat) :=
  match parseProgram text with
  | .ok file => (file.typeDeclarationAt? ⟨line, column⟩).map fun n => (n.position.line, n.position.column)
  | .error _ => none

-- A value's, a part's, a number's: the type it has.
#guard typeDeclAt steps 4 14 == some (1, 6)
#guard typeDeclAt types 3 17 == some (1, 6)
#guard typeDeclAt types 3 5 == some (2, 6)
#guard typeDeclAt tags 2 16 == some (1, 6)
-- A type, and a value of a built-in type: nothing.
#guard typeDeclAt types 1 6 == none
#guard typeDeclAt steps 6 10 == some (12, 12)

-- Renaming the parameter updates requires. The result in ensures is contextual.
def clauses := "type N: int\nfn f(result: N): N\n  requires result > 1\n  ensures result >= 0\n{ return result }"
#guard related clauses 3 12 == [(2, 6), (3, 12), (5, 10)]
#guard related clauses 4 12 == []

end ButtermilkTest.Names
