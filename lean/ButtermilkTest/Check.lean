import Buttermilk
import ButtermilkText

/-!
# Checking a file

T1: the representation must be a primitive. T3: a type name starts with an
uppercase ASCII letter, then has only ASCII letters and digits (notebook:
reference/types).
-/

namespace ButtermilkTest.Check

open Buttermilk ButtermilkText

/-- The text reads, and the checker accepts it. -/
def accepted (text : String) : Bool :=
  match parse text with
  | .ok file => (check file).isEmpty
  | .error _ => false

/-- The text reads, and the checker gives exactly these errors: each an ID, a
line and column, and what was found. -/
def refusedWith (text : String) (errors : List (ErrorId × Nat × Nat × Found)) : Bool :=
  match parse text with
  | .ok file =>
    (check file).map (fun e => (e.id, e.position.line, e.position.column, e.found)) == errors
  | .error _ => false

/-- The text reads, and the checker's errors print as this text. -/
def printsAs (text : String) (printed : String) : Bool :=
  match parse text with
  | .ok file => "\n\n".intercalate ((check file).map Error.render) == printed
  | .error _ => false

-- Accepted names.
#guard accepted "type Celsius: u8"
#guard accepted "type HTTPServer: u8"
#guard accepted "type Utf8: u8"
#guard accepted "type C: u8"
#guard accepted "type U8: u8"

-- T3: names refused, at the name, naming the character that breaks the rule.
#guard refusedWith "type celsius: u8" [(.T3, 1, 6, .within 'c' "celsius")]
#guard refusedWith "type 8Bit: u8" [(.T3, 1, 6, .within '8' "8Bit")]
#guard refusedWith "type Celsius_C: u8" [(.T3, 1, 6, .within '_' "Celsius_C")]
#guard refusedWith "type Celsius-C: u8" [(.T3, 1, 6, .within '-' "Celsius-C")]
#guard refusedWith "type Célsius: u8" [(.T3, 1, 6, .within 'é' "Célsius")]

-- T1: a representation that is not a primitive.
#guard refusedWith "type Celsius: Kelvin" [(.T1, 1, 15, .text "Kelvin")]

-- Both rules in one declaration: T1 first, then T3.
#guard refusedWith "type celsius: Kelvin"
  [(.T1, 1, 15, .text "Kelvin"), (.T3, 1, 6, .within 'c' "celsius")]

-- Across declarations, in the order they are written.
#guard refusedWith "type celsius: u8\ntype Celsius: Kelvin"
  [(.T3, 1, 6, .within 'c' "celsius"), (.T1, 2, 15, .text "Kelvin")]

-- How T3 prints: what is wrong, and the rule, not a suggested name.
#guard printsAs "type Célsius: u8"
  "error[T3]: `é` is not an ASCII letter or digit\n  at 1:6\n  found: `é` in `Célsius`\n  write: a name with only ASCII letters and digits"
#guard printsAs "type celsius: u8"
  "error[T3]: a type name must start with an uppercase letter\n  at 1:6\n  found: `c` in `celsius`\n  write: a name starting with A–Z"

-- T3: an empty name, which the parser never gives but the checker still refuses.
def emptyName : TypeDecl :=
  { name := "", namePosition := ⟨1, 6⟩, representation := "u8", representationPosition := ⟨1, 8⟩ }

#guard (check ⟨[emptyName]⟩).map (·.id) == [.T3]

-- T4: each repeat of a name, at its name; the first declaration has no error.
#guard refusedWith "type Celsius: u8\ntype Kelvin: u8\ntype Celsius: u8"
  [(.T4, 3, 6, .text "Celsius")]

-- A name declared three times: both repeats point back to the first.
#guard refusedWith "type Celsius: u8\ntype Celsius: u8\ntype Celsius: u8"
  [(.T4, 2, 6, .text "Celsius"), (.T4, 3, 6, .text "Celsius")]
#guard printsAs "type Celsius: u8\ntype Celsius: u8\ntype Celsius: u8"
  ("error[T4]: `Celsius` is already declared at 1:6\n  at 2:6\n  found: `Celsius`\n  write: a different name, or remove this declaration" ++
   "\n\n" ++
   "error[T4]: `Celsius` is already declared at 1:6\n  at 3:6\n  found: `Celsius`\n  write: a different name, or remove this declaration")

-- Names are case-sensitive.
#guard accepted "type Celsius: u8\ntype CELSIUS: u8"

-- The order within one declaration: T1, then T3, then T4.
#guard refusedWith "type celsius: u8\ntype celsius: Kelvin"
  [(.T3, 1, 6, .within 'c' "celsius"),
   (.T1, 2, 15, .text "Kelvin"), (.T3, 2, 6, .within 'c' "celsius"), (.T4, 2, 6, .text "celsius")]

end ButtermilkTest.Check
