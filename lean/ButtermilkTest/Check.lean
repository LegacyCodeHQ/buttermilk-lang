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
def refusedWith (text : String) (errors : List (ErrorId × Nat × Nat × String)) : Bool :=
  match parse text with
  | .ok file =>
    (check file).map (fun e => (e.id, e.position.line, e.position.column, e.found))
      == errors.map (fun (id, line, column, found) => (id, line, column, Found.text found))
  | .error _ => false

-- Accepted names.
#guard accepted "type Celsius: u8"
#guard accepted "type HTTPServer: u8"
#guard accepted "type Utf8: u8"
#guard accepted "type C: u8"
#guard accepted "type U8: u8"

-- T3: names refused.
#guard refusedWith "type celsius: u8" [(.T3, 1, 6, "celsius")]
#guard refusedWith "type 8Bit: u8" [(.T3, 1, 6, "8Bit")]
#guard refusedWith "type Celsius_C: u8" [(.T3, 1, 6, "Celsius_C")]
#guard refusedWith "type Celsius-C: u8" [(.T3, 1, 6, "Celsius-C")]
#guard refusedWith "type Célsius: u8" [(.T3, 1, 6, "Célsius")]

-- T1: a representation that is not a primitive.
#guard refusedWith "type Celsius: Kelvin" [(.T1, 1, 15, "Kelvin")]

-- Both rules, in the order they are written.
#guard refusedWith "type celsius: Kelvin" [(.T3, 1, 6, "celsius"), (.T1, 1, 15, "Kelvin")]

end ButtermilkTest.Check
