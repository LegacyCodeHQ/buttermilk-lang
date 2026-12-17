import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Lists

`list<T>` and `list<T>+` (notebook: reference/lists): what reads, L1–L4, granted
operations, the layout and what the reference records.
-/

namespace ButtermilkTest.Lists

open Buttermilk ButtermilkText

/-- Every error's ID and where; or the reading error. -/
def all (text : String) : List (ErrorId × Nat × Nat) :=
  match parseProgram (withProcess text) with
  | .ok file => (checkAll file).map fun e => (e.id, e.position.line, e.position.column)
  | .error e => [(e.id, e.position.line, e.position.column)]

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def base := "type Count: int\ntype Name: string\ntype Names: list<Name>\ntype Arguments: list<Name>+\nop Arguments: first, count\n"

def uses := "let a: Arguments = [\"x\"]\nlet n: Count = a.count\nlet f: Name = a.first\nlet ns: Names = []\n"

-- A list, empty or not; one or more, with `first` and `count` granted.
#guard all (base ++ uses) |>.all (fun e => e.1 == .U4 || e.1 == .U13)

-- L1: a list's items are of a declared type.
#guard all "type Names: list<string>" |>.any (·.1 == .L1)
#guard all "type Names: list<Name>" |>.any (·.1 == .L1)
-- L2: a one-or-more list is not empty.
#guard all (base ++ "let a: Arguments = []") |>.any (·.1 == .L2)
-- L3: only a list is written in brackets.
#guard all (base ++ "let a: Name = [\"x\"]") |>.any (·.1 == .L3)
-- L4: only a one-or-more list has `first`.
#guard all (base ++ "op Names: first") |>.any (·.1 == .L4)
-- O4: an operation not granted; O2: `+` on a list, `count` on a number.
#guard all (base ++ "let ns: Names = []\nlet n: Count = ns.count") |>.any (·.1 == .O4)
#guard all (base ++ "op Names: +") |>.any (·.1 == .O2)
#guard all "type Meters: int\nop Meters: count" |>.any (·.1 == .O2)
-- L5: `count` gives a `Count` stored as `int`, which the program declares or imports.
#guard all "type Name: string\ntype Names: list<Name>\nop Names: count" |>.any (·.1 == .L5)
#guard all "type Count: string\ntype Name: string\ntype Names: list<Name>\nop Names: count" |>.any (·.1 == .L5)

-- Reading errors.
#guard all "type Names: list<Name" |>.any (·.1 == .P30)
#guard all (base ++ "let a: Arguments = [\"x\" \"y\"]") |>.any (·.1 == .P29)

-- The layout.
#guard formatsAs "type Name: string\ntype Names:list < Name > +\nlet a: Names = [\"x\",\"y\"]"
  "type Name: string\ntype Names: list<Name>+\n\nlet a: Names = [\"x\", \"y\"]\n"

end ButtermilkTest.Lists
