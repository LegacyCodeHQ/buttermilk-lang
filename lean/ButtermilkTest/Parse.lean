import ButtermilkText

/-!
# Reading a file

The parser reads the shape of a declaration, `type Name: representation`, and
nothing more (notebook: reference/types).
-/

namespace ButtermilkTest.Parse

open Buttermilk ButtermilkText

/-- The text reads as exactly these declarations. -/
def readsAs (text : String) (decls : List TypeDecl) : Bool :=
  match parse text with
  | .ok file => file.decls == decls
  | .error _ => false

/-- The text cannot be read, and the error has this ID, position and found text. -/
def refusedWith (text : String) (id : ErrorId) (line column : Nat) (found : Found) : Bool :=
  match parse text with
  | .ok _ => false
  | .error e => e.id == id && e.position == { line, column } && e.found == found

/-- The text cannot be read, and the error prints as this text. -/
def printsAs (text : String) (printed : String) : Bool :=
  match parse text with
  | .ok _ => false
  | .error e => e.render == printed

-- Accepted.
#guard readsAs "type Celsius: u8"
  [{ name := "Celsius", namePosition := ⟨1, 6⟩,
     representation := "u8", representationPosition := ⟨1, 15⟩ }]

-- Accepted: two declarations on separate lines, with long words. Reading must take
-- time in proportion to the text; this once took minutes.
#guard readsAs "type Celsius: u8\ntype HTTPServer: Kelvin"
  [{ name := "Celsius", namePosition := ⟨1, 6⟩,
     representation := "u8", representationPosition := ⟨1, 15⟩ },
   { name := "HTTPServer", namePosition := ⟨2, 6⟩,
     representation := "Kelvin", representationPosition := ⟨2, 18⟩ }]

-- P1: a missing `type`.
#guard refusedWith "Celsius: u8" .P1 1 1 (.text "Celsius")

-- P2: a missing name.
#guard refusedWith "type : u8" .P2 1 6 (.text ":")

-- P3: a missing `:`.
#guard refusedWith "type Celsius u8" .P3 1 14 (.text "u8")

-- P4: a missing representation, at the end of the text.
#guard refusedWith "type Celsius:" .P4 1 14 .endOfFile

-- Positions count lines from 1: the error is on the second line.
#guard refusedWith "type Celsius: u8\ntype Kelvin u8" .P3 2 13 (.text "u8")

-- How an error prints.
#guard printsAs "type Celsius u8"
  "error[P3]: expected `:` after the type's name\n  at 1:14\n  found: `u8`\n  write: type Celsius: u8"

end ButtermilkTest.Parse
