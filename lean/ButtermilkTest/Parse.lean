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

/-- The text cannot be read. -/
def refused (text : String) : Bool :=
  match parse text with
  | .ok _ => false
  | .error _ => true

-- Accepted.
#guard readsAs "type Celsius: u8" [{ name := "Celsius", representation := "u8" }]

-- Refused: a missing `type`.
#guard refused "Celsius: u8"

-- Refused: a missing name.
#guard refused "type : u8"

-- Refused: a missing `:`.
#guard refused "type Celsius u8"

-- Refused: a missing representation.
#guard refused "type Celsius:"

end ButtermilkTest.Parse
