import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Reading types with parts, choices and values

The grammar on text: what it reads, the reading errors it gives, and the checker on
what it reads.
-/

namespace ButtermilkTest.Grammar

open Buttermilk ButtermilkText

/-- The text reads, and its AST prints as this. -/
def reads (text : String) : Bool :=
  match parse text with
  | .ok _ => true
  | .error _ => false

/-- The text cannot be read, with this error ID at this line and column. -/
def refusedWith (text : String) (id : ErrorId) (line column : Nat) : Bool :=
  match parse text with
  | .ok _ => false
  | .error e => e.id == id && e.position == ⟨line, column⟩

/-- The IDs of the checker's errors for text that reads. -/
def checks (text : String) : List ErrorId :=
  match parse text with
  | .ok file => (ruleErrors file).map (·.id)
  | .error e => [e.id]

-- Every kind of declaration reads.
#guard reads "type Meters: int"
#guard reads "type Point: (x: Meters, y: Meters)"
#guard reads "type Light: on | off"
#guard reads "type Shape: circle(radius: Meters) | square(side: Meters)"
#guard reads "type Path: step(distance: Meters, rest: Path) | end"
#guard reads "let room: Celsius = 25"
#guard reads "let origin: Point = (x = 0, y = 0)"
#guard reads "let l: Light = on"
#guard reads "let s: Shape = circle(radius = 5)"
#guard reads "let line: Line = (start = (x = 0, y = 0), end = (x = 5, y = 5))"

-- What it reads, end to end through the checker.
#guard checks "type Meters: int\ntype Point: (x: Meters, y: Meters)\nlet origin: Point = (x = 0, y = 0)" == []
#guard checks "type Meters: int\ntype Shape: circle(radius: Meters) | square(side: Meters)\nlet s: Shape = circle(radius = 5)" == []
#guard checks "type Path: step(distance: Meters, rest: Path) | end\ntype Meters: int\nlet w: Path = step(distance = 3, rest = end)" == []
#guard checks "type Celsius: int\nlet room: Celsius = 2147483648" == [.V5]
#guard checks "type Celsius: u9" == [.T1]
#guard checks "type Switch: on" == [.T1]
#guard checks "type Meters: int\ntype Shape: circle(radius: Meters)" == [.T11]
#guard checks "type Node: (next: Node)" == [.T9]

-- Positions come from the text.
#guard (match parse "type Meters: int\nlet room: Meters = 2147483648" with
  | .ok file => (ruleErrors file).map (fun e => (e.id, e.position)) == [(.V5, ⟨2, 20⟩)]
  | .error _ => false)

-- Reading errors.
#guard refusedWith "let" .P2 1 4
#guard refusedWith "let room" .P3 1 9
#guard refusedWith "let room:" .P4 1 10
#guard refusedWith "let room: Celsius 25" .P5 1 19
#guard refusedWith "let room: Celsius =" .P6 1 20
#guard refusedWith "let p: Point = (= 0)" .P7 1 17
#guard refusedWith "type Point: (x Meters)" .P8 1 16
#guard refusedWith "let p: Point = (x 0)" .P8 1 19
#guard refusedWith "type Point: (x: Meters y: Meters)" .P9 1 24
#guard refusedWith "let p: Point = (x = 0" .P9 1 22
#guard refusedWith "type Light: on |" .P10 1 17
#guard refusedWith "type type: int" .P11 1 6
#guard refusedWith "let let: A = 1" .P11 1 5
#guard refusedWith "type Point: (type: Meters)" .P11 1 14

end ButtermilkTest.Grammar
