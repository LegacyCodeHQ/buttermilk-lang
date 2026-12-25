import ButtermilkText
import Buttermilk

/-!
# Imports

`import shapes { Square, twice }` (notebook: reference/imports): what reads, I1–I6,
U14, the layout, and what running a program of several files records.
-/

namespace ButtermilkTest.Imports

open Buttermilk ButtermilkText

/-- Each error's ID, line and column, for `text` with these other files. -/
def all (text : String) (sources : List (String × String)) : List (ErrorId × Nat × Nat) :=
  match readProgram text sources with
  | .ok p => p.errors.map fun e => (e.id, e.position.line, e.position.column)
  | .error es => es.map fun e => (e.id, e.position.line, e.position.column)

/-- Each error's ID. -/
def ids (text : String) (sources : List (String × String)) : List ErrorId :=
  (all text sources).map (·.1)

/-- What running a valid program's tests records. -/
def records (text : String) (sources : List (String × String)) : Option (List String) :=
  match readProgram text sources with
  | .ok p =>
    if p.errors.isEmpty then
      some ((IR.runTestsIR (IR.lower "" p.forIR)).flatMap fun (_, r) => r.getD ["does not run"])
    else none
  | .error _ => none

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

/-- A library: a type with a function of its own, a plain function, an entry point
its tests call, a type nothing uses, and a test. -/
def shapes := "type Meters: int\nop Meters: +\ntype Square: (side: Meters)\n" ++
  "fn (square: Square) perimeter(): Meters {\n  return square.side + square.side\n}\n" ++
  "fn twice(length: Meters): Meters {\n  return length + length\n}\n" ++
  "entry fn measure(square: Square): Meters {\n  return twice(square.perimeter())\n}\n" ++
  "test measures {\n  measure((side = 1))\n}\n"

def lib := [("shapes", shapes)]

/-- A program using `shapes`, through `names`. -/
def shop (names : String) := s!"import shapes \{ {names} }\n" ++
  "let box: Square = (side = 3)\n" ++
  "entry fn pay(): Meters {\n  return twice(box.perimeter())\n}\n" ++
  "test runs {\n  pay()\n}\n"

-- Accepted: the library on its own, and a program taking what it uses from it.
#guard ids shapes [] == []
#guard ids (shop "Square, Meters, twice") lib == []
-- Running records the program's tests only; the library's do not run.
#guard records (shop "Square, Meters, twice") lib == some ["test runs", "  pay()", "  returns 12"]

-- I1: an import names a file that exists.
#guard all (shop "Square") [] == [(.I1, 1, 8)]
-- I2: a name the file declares, and gives: no entry point, nothing undeclared.
#guard all (shop "Square, Meters, twice, measure") lib == [(.I2, 1, 40)]
#guard all (shop "Square, Meters, twice, Circle") lib == [(.I2, 1, 40)]
-- I3: taken twice, or taken and declared here; declared in two files.
#guard ids (shop "Square, Meters, twice, twice") lib == [.I3]
#guard ids ("import shapes { Square, Meters, twice }\ntype Meters: int\n" ++
  "let box: Square = (side = 3)\nentry fn pay(): Meters {\n  return twice(box.perimeter())\n}\n") lib == [.I3]
#guard ids ("import shapes { Square, twice }\ntype Meters: int\n" ++
  "let box: Square = (side = 3)\nentry fn pay(): Square {\n  return box\n}\n") lib |>.contains .I3
-- I4: what the file uses, it declares or imports.
#guard all (shop "Square, twice") lib == [(.I4, 3, 17)]
-- I5: an imported file with errors.
#guard all (shop "Square, Meters, twice") [("shapes", shapes ++ "let bad: Meters = \"x\"\n")] == [(.I5, 1, 8)]
-- What a library declares and the program does not use is not reported; the
-- library's unused `Meters` operation is used by it.
#guard ids (shop "Square, Meters, twice") [("shapes", shapes ++ "type Unused: int\n")] == []
/-- Returning the input cannot satisfy a guarantee that the result grows. -/
private def increase (body : String) : String :=
  "fn increase(x: Quantity): Quantity ensures result > x { return " ++ body ++ " }\n"

private def runIncrease := "entry fn run(x: Quantity): Quantity { return increase(x) }\n"
private def quantity := "type Quantity: int\nop Quantity: +\n"
private def importsQuantity := "import quantity { Quantity }\n"
private def importsIncrease := "import quantity { Quantity, increase }\n"

-- An unused operation from a dependency must not stop checking the application's contracts.
#guard ids (importsQuantity ++ increase "x" ++ runIncrease) [("quantity", quantity)] == [.K5]
#guard ids (importsQuantity ++ (increase "x").replace "result > x" "result >= x" ++ runIncrease)
  [("quantity", quantity)] == []
#guard ids (importsQuantity ++ "entry fn run(x: Quantity): Quantity { return x }\n")
  [("quantity", quantity)] == []

-- Check a dependency's contracts, including one the application never uses.
#guard all (importsIncrease ++ runIncrease) [("quantity", quantity ++ increase "x")] == [(.I5, 1, 8)]
#guard all (importsQuantity ++ "entry fn run(x: Quantity): Quantity { return x }\n")
  [("quantity", quantity ++ increase "x")] == [(.I5, 1, 8)]
#guard (irCommand "app.bm" (importsIncrease ++ runIncrease) [("quantity", quantity ++ increase "x")]).exit == 1

-- An unused import in a dependency must not suppress that dependency's false contract.
#guard all (importsIncrease ++ runIncrease)
  [("quantity", "import extra { Spare }\n" ++ quantity ++ increase "x"), ("extra", "type Spare: int\n")] ==
    [(.I5, 1, 8)]

-- I6: imports form no cycle.
#guard ids "import a { A }\nentry fn f(x: A): A {\n  return x\n}\n"
  [("a", "import b { B }\ntype A: int\n"), ("b", "import a { A }\ntype B: int\n")] == [.I6]
-- U14: every name imported is used.
#guard all (shop "Square, Meters, twice, Square") lib |>.contains (.I3, 1, 40)
#guard all ("import shapes { Square, Meters, twice }\nlet box: Square = (side = 3)\n" ++
  "entry fn pay(): Meters {\n  return box.perimeter()\n}\ntest runs {\n  pay()\n}\n") lib == [(.U14, 1, 33)]
-- A program has an entry point of its own (U13): the library's do not count.
#guard (ids "import shapes { Square }\nlet box: Square = (side = 3)\n" lib).contains .U13
-- The old list count result type is no longer exported.
#guard ids "import std.lists { Count }\nentry fn f(c: Count): Count {\n  return c\n}\n"
  [("std.lists", include_str "../../std/lists.bm")] == [.I2]

-- P32: imports come first.
#guard (match parse "type A: int\nimport a { B }" with
  | .error e => some (e.id, e.position.line, e.position.column)
  | .ok _ => none) == some (.P32, 2, 1)
-- P33: an import names a file, then the names it takes in braces.
#guard (match parse "import a" with | .error e => some e.id | .ok _ => none) == some .P33
#guard (match parse "import a { }" with | .error e => some e.id | .ok _ => none) == some .P33

-- The layout: one import a line, `{ … }` with spaces inside, a blank line after.
#guard formatsAs "import  std . lists{appendItem,count}\nimport a{B}\ntype A: int"
  "import std.lists { appendItem, count }\nimport a { B }\n\ntype A: int\n"

end ButtermilkTest.Imports
