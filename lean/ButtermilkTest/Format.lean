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
     | .ok after => toString (repr after.erase) == toString (repr before.erase)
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

-- F5: parts, choices and values on one line.
#guard formatsAs "type Point:( x :Meters ,y:Meters )" "type Point: (x: Meters, y: Meters)\n"
#guard formatsAs "type Shape:circle (radius:Meters)|square( side : Meters)"
  "type Shape: circle(radius: Meters) | square(side: Meters)\n"
#guard formatsAs "type Light: on|off" "type Light: on | off\n"
#guard formatsAs "let origin:Point=( x=0,y = 0 )" "let origin: Point = (x = 0, y = 0)\n"
#guard formatsAs "let s : Shape = circle ( radius = 5 )" "let s: Shape = circle(radius = 5)\n"
#guard formatsAs "let w: Path = step(distance = 3, rest = step(distance = 4, rest = end))"
  "let w: Path = step(distance = 3, rest = step(distance = 4, rest = end))\n"

-- F6: a declaration written across lines comes back on one line.
#guard formatsAs "type Line: (\n  start: Point,\n  end: Point\n)" "type Line: (start: Point, end: Point)\n"

-- F7: no blank lines, whatever the mix of declarations.
#guard formatsAs "type A: u8\n\n\nlet a: A = 1\n\ntype B: on | off\n"
  "type A: u8\nlet a: A = 1\ntype B: on | off\n"

-- The promises hold with the new syntax.
#guard promisesHold "type Point:( x :Meters ,y:Meters )\nlet p:Point=(x=0,y=(a=1))"
#guard promisesHold "type S:a(x:T)|b\nlet v: S = a(x = 3)\n\n"

end ButtermilkTest.Format
