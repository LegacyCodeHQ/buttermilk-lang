import ButtermilkText

/-!
# Formatting

The layout F1–F4, and the promises: formatting keeps meaning and changes nothing in
text already formatted.
-/

namespace ButtermilkTest.Format

open Buttermilk ButtermilkText

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

/-- Formatting the text keeps its meaning and formatting it again changes nothing. -/
def promisesHold (text : String) : Bool :=
  match format text, parse text with
  | .ok out, .ok before =>
    (match parse out with
     | .ok after => after.shape == before.shape
     | .error _ => false) &&
    (match format out with
     | .ok again => again == out
     | .error _ => false)
  | _, _ => false

-- Already in the layout: unchanged.
#guard formatsAs "type Celsius: u8\n" "type Celsius: u8\n"

-- F1: one space after `type`.
#guard formatsAs "type   Celsius: u8\n" "type Celsius: u8\n"

-- F2: no space before `:`, one after.
#guard formatsAs "type Celsius :u8\n" "type Celsius: u8\n"
#guard formatsAs "type Celsius   :   u8\n" "type Celsius: u8\n"

-- F3: one declaration per line, blank lines and indentation removed.
#guard formatsAs "type A: u8 type B: u8" "type A: u8\ntype B: u8\n"
#guard formatsAs "  type A: u8\n\n\n\ttype B: u8\n" "type A: u8\ntype B: u8\n"
#guard formatsAs "type A:\nu8\n" "type A: u8\n"

-- F4: a single final newline, added or trimmed.
#guard formatsAs "type Celsius: u8" "type Celsius: u8\n"
#guard formatsAs "type Celsius: u8\n\n\n" "type Celsius: u8\n"

-- A file with no declarations is empty.
#guard formatsAs "" ""
#guard formatsAs "\n\n  \n" ""

-- Names and representations are kept as written, even ones the checker refuses.
#guard formatsAs "type   celsius :Kelvin" "type celsius: Kelvin\n"

-- Text that cannot be read gives its reading error.
#guard (match format "type Celsius u8" with
  | .error e => e.id == .P3
  | .ok _ => false)

-- Meaning kept and idempotent.
#guard promisesHold "type Celsius: u8"
#guard promisesHold "  type   Celsius :u8  \n\n\ttype HTTPServer: Kelvin\n\n"
#guard promisesHold "type celsius: Kelvin type Célsius: u8"
#guard promisesHold ""

end ButtermilkTest.Format
