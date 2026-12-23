import ButtermilkText.Format
import ButtermilkText.Program

/-!
# A copy with some parts changed

Which copies are allowed, what each refused one says, and that a copy is the value it
stands for. What copies give is the conformance example `copy_parts.bm`, which every
target runs (notebook: reference/values#copying-with-changes).
-/

namespace ButtermilkTest.Copy

open Buttermilk ButtermilkText

/-- The errors as the author sees them. -/
private def errors (text : String) : List (ErrorId × Found) :=
  match readProgram text [] with
  | .ok program => program.errors.map fun e => (e.id, e.found)
  | .error errors => errors.map fun e => (e.id, e.found)

private def program (value : String) : String :=
  "type Day: int\ntype Name: string\ntype Light: on | off\n" ++
  "type Milestone: (name: Name, day: Day)\ntype Pair: (left: Milestone, right: Milestone)\n" ++
  "type Twin: (name: Name, day: Day)\n" ++
  "entry fn day(m: Milestone, t: Twin, p: Pair, l: Light): Milestone {\n" ++
  "  return " ++ value ++ "\n}\n"

/-- The errors in the copy, apart from those about what the program leaves unused. -/
private def copyErrors (value : String) : List (ErrorId × Found) :=
  (errors (program value)).filter fun e => !(e.1.code.startsWith "U")

#guard copyErrors "(m with day = 12)" == []
#guard copyErrors "(m with name = \"Beta\")" == []
#guard copyErrors "(p.left with day = p.right.day)" == []

-- What is copied is a name, or a part of one, of the expected type, which has parts.
#guard copyErrors "(x with day = 12)" == [(.V6, .text "x")]
#guard copyErrors "(p.middle with day = 12)" == [(.V6, .text "p.middle")]
#guard copyErrors "(l with day = 12)" == [(.V6, .text "l")]
#guard copyErrors "(p with left = m)" == [(.V6, .text "p")]
#guard copyErrors "(day(m, t, p, l) with day = 12)" == [(.P40, .text "with")]

-- Another type with the same parts is still another type.
#guard copyErrors "(t with day = 12)" == [(.V6, .text "t")]

-- The parts are declared, each once, in order, and some are kept.
#guard copyErrors "(m with days = 12)" == [(.V6, .text "days")]
#guard copyErrors "(m with day = 12, day = 13)" == [(.V6, .text "day")]
#guard copyErrors "(m with day = 12, name = \"Beta\")" == [(.V6, .text "name")]
#guard copyErrors "(m with name = \"Beta\", day = 12)" == [(.V6, .text "m")]
#guard copyErrors "(m with day = \"Beta\")" == [(.V5, .text "\"")]

-- A copy has its parentheses, and gives at least one part.
#guard copyErrors "m with day = 12" == [(.P22, .text "with")]
#guard copyErrors "(m with)" == [(.P7, .text ")")]
#guard copyErrors "((m with day = 12))" == [(.P40, .text "(")]

-- The formatter keeps it a copy, spaced as parts are.
#guard match format (program "(m   with day=12)"), format (program "(m with day = 12)") with
  | .ok loose, .ok neat => loose == neat && neat.contains "return (m with day = 12)\n"
  | _, _ => false

/-- Whether two values are the same once the file is resolved, positions apart. -/
private def same (one other : String) : Bool :=
  match parseProgram (program one), parseProgram (program other) with
  | .ok a, .ok b => decide (a.erase = b.erase)
  | _, _ => false

-- A copy is the value it stands for, inside other values too.
#guard same "(m with day = 12)" "(name = m.name, day = 12)"
#guard same "(p.left with name = \"Beta\")" "(name = \"Beta\", day = p.left.day)"
#guard !same "(m with day = 12)" "(name = m.name, day = 13)"
#guard !same "(t with day = 12)" "(name = t.name, day = 12)"

end ButtermilkTest.Copy
