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

/-- Formatting the text keeps its meaning, apart from the order of a platform's
members, and formatting it again changes nothing. -/
def promisesHold (text : String) : Bool :=
  match format text, parse text with
  | .ok out, .ok before =>
    (match parse out with
     | .ok after => decide (after.erase.grouped = before.erase.grouped)
     | .error _ => false) &&
    (match format out with
     | .ok again => again == out
     | .error _ => false)
  | _, _ => false

-- Already in the layout: unchanged.
#guard formatsAs "type Celsius: int\n" "type Celsius: int\n"

-- F1: one space after `type`.
#guard formatsAs "type   Celsius: int\n" "type Celsius: int\n"

-- F2: no space before `:`, one after.
#guard formatsAs "type Celsius :int\n" "type Celsius: int\n"
#guard formatsAs "type Celsius   :   int\n" "type Celsius: int\n"

-- F3: one declaration per line, blank lines and indentation removed.
#guard formatsAs "type A: int type B: int" "type A: int\ntype B: int\n"
#guard formatsAs "  type A: int\n\n\n\ttype B: int\n" "type A: int\ntype B: int\n"
#guard formatsAs "type A:\nint\n" "type A: int\n"

-- F4: a single final newline, added or trimmed.
#guard formatsAs "type Celsius: int" "type Celsius: int\n"
#guard formatsAs "type Celsius: int\n\n\n" "type Celsius: int\n"

-- A file with no declarations is empty.
#guard formatsAs "" ""
#guard formatsAs "\n\n  \n" ""

-- Names and representations are kept as written, even ones the checker refuses.
#guard formatsAs "type   celsius :Kelvin" "type celsius: Kelvin\n"

-- Text that cannot be read gives its reading error.
#guard (match format "type Celsius int" with
  | .error e => e.id == .P3
  | .ok _ => false)

-- Meaning kept and idempotent.
#guard promisesHold "type Celsius: int"
#guard promisesHold "  type   Celsius :int  \n\n\ttype HTTPServer: Kelvin\n\n"
#guard promisesHold "type celsius: Kelvin type Célsius: int"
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

-- F7: one blank line where the kind of declaration changes, however many were
-- written, and none between declarations of the same kind.
#guard formatsAs "type A: int\n\n\nlet a: A = 1\ntype B: on | off\n"
  "type A: int\n\nlet a: A = 1\n\ntype B: on | off\n"
#guard formatsAs "type A: int\n\ntype B: int\nlet a: A = 1\n\n\nlet b: B = 2"
  "type A: int\ntype B: int\n\nlet a: A = 1\nlet b: B = 2\n"

-- F7: an `op` on the type just above it follows it with no blank line, and so does
-- another `op` on that type; the next type is apart.
#guard formatsAs "type Meters: int\n\nop Meters: +\ntype S: int"
  "type Meters: int\nop Meters: +\n\ntype S: int\n"
#guard formatsAs "type P: int\nop P: +\nop P: -\nlet x: P = 1"
  "type P: int\nop P: +\nop P: -\n\nlet x: P = 1\n"

-- F7: an `op` on another type than the one just above it is apart.
#guard formatsAs "type A: int\ntype B: int\nop A: +"
  "type A: int\ntype B: int\n\nop A: +\n"

-- The promises hold with the new syntax.
#guard promisesHold "type Point:( x :Meters ,y:Meters )\nlet p:Point=(x=0,y=(a=1))"
#guard promisesHold "type S:a(x:T)|b\nlet v: S = a(x = 3)\n\n"
#guard promisesHold "type M: int op M: + type N: int op M: - let a: M = 1 let b: N = 2"

-- A negative number keeps its `-` against the digits; a `-` that is an operation
-- does not.
#guard formatsAs "type M: int\nop M: +, -\ntype P: (x: M, y: M)\nlet a: M = - 5\nlet b: M = a - -3"
  "type M: int\nop M: +, -\n\ntype P: (x: M, y: M)\n\nlet a: M = -5\nlet b: M = a - -3\n"

-- A match is a value: it stays on the line of what it follows, `return`, `=` or `(`,
-- and each arm's `=>` is one operator. After a block's steps it starts a line.
def returnMatch := "type Mode: on | off\ntype N: int\nop N: <=\n\n" ++
  "fn f(mode: Mode, n: N): N {\n  return match mode {\n    on => if 1 <= n {\n      1\n    } else {\n      0\n    }\n" ++
  "    off => 0\n  }\n}\n\nentry fn run(mode: Mode, n: N): N {\n  return f(mode, n)\n}\n"
#guard formatsAs returnMatch returnMatch
#guard formatsAs "type Mode: on | off\ntype N: int\n\nfn f(mode: Mode): N {\n  return match mode {\n    on =>   1\n    off=>0\n  }\n}\n"
  "type Mode: on | off\ntype N: int\n\nfn f(mode: Mode): N {\n  return match mode {\n    on => 1\n    off => 0\n  }\n}\n"
def blockMatch := "type Mode: on | off\ntype N: int\n\nfn f(mode: Mode, other: Mode): N {\n  return match mode {\n" ++
  "    on => {\n      let n: N = 1\n      match other {\n        on => n\n        off => 0\n      }\n    }\n    off => 0\n  }\n}\n"
#guard formatsAs blockMatch blockMatch
#guard formatsAs (blockMatch.replace "= 1\n      match" "= 1 match") blockMatch
#guard promisesHold blockMatch
#guard promisesHold returnMatch

-- A platform's list type keeps `<` and `>` against its item, as a declaration's does.
#guard formatsAs "type Name: string\nplatform Process {\n  in type Arguments: list < Name >\n}\n"
  "type Name: string\n\nplatform Process {\n  in type Arguments: list<Name>\n}\n"

-- A block's last value written with parts starts a line after the step before it.
def blockRecord := "type N: int\ntype P: (n: N)\ntype Mode: on | off\n\nplatform Store {\n  fn next(): N\n}\n\n" ++
  "entry fn f(mode: Mode): P needs { Store } {\n  return match mode {\n    on => {\n      let n: N = Store.next()\n" ++
  "      (n = n)\n    }\n    off => (n = 0)\n  }\n}\n"
#guard formatsAs blockRecord blockRecord
#guard formatsAs (blockRecord.replace "Store.next()\n      (n = n)" "Store.next() (n = n)") blockRecord
#guard promisesHold blockRecord

-- `when`, `and` and `or` stay on their guarantee's line.
#guard formatsAs
  ("type Attempt: first | retry\ntype Step: show | leave\nfn step(attempt: Attempt, other: Attempt): Step\n" ++
   "  ensures result == show or result == leave when attempt == retry and other == first\n{\n  return show\n}\n")
  ("type Attempt: first | retry\ntype Step: show | leave\n\nfn step(attempt: Attempt, other: Attempt): Step\n" ++
   "  ensures result == show or result == leave when attempt == retry and other == first\n{\n  return show\n}\n")

-- A block's last value starts a line after a step, even when it is an `if` or a `for`.
#guard formatsAs
  ("type N: int\nop N: <\ntype Pick: low | high\nfn f(a: N, b: N): Pick {\n  return match low {\n" ++
   "    low => {\n      let c: N = a if c < b {\n        low\n      } else {\n        high\n      }\n    }\n    high => high\n  }\n}\n")
  ("type N: int\nop N: <\n\ntype Pick: low | high\n\nfn f(a: N, b: N): Pick {\n  return match low {\n" ++
   "    low => {\n      let c: N = a\n      if c < b {\n        low\n      } else {\n        high\n      }\n    }\n    high => high\n  }\n}\n")

-- A platform's members in groups: `in`, `out` and `in out` types, then functions with
-- no clause, with `assumes` alone, with `promises` alone, and with both. Each group
-- keeps the order it was written in; a blank line comes between groups and before
-- each function with a clause.
def platformGit :=
  "type P: string\n\nplatform Git {\n  in type Remote: string\n  in type Hint: string\n\n" ++
  "  out type Mode: on | off\n\n  in out type Ref: string\n\n" ++
  "  fn inspect(path: P): Mode\n  fn local(path: P): Mode\n\n" ++
  "  fn fetch(path: P): Mode\n    assumes \"a\"\n\n  fn push(path: P): Mode\n    assumes \"b\"\n}\n"
#guard formatsAs platformGit platformGit
#guard formatsAs
  ("type P: string\nplatform Git {\n  fn inspect(path: P): Mode\n  in out type Ref: string\n" ++
   "  fn fetch(path: P): Mode\n    assumes \"a\"\n  out type Mode: on | off\n  in type Remote: string\n" ++
   "  fn push(path: P): Mode\n    assumes \"b\"\n  fn local(path: P): Mode\n  in type Hint: string\n}\n")
  platformGit
#guard promisesHold platformGit

def platformPromises :=
  "type Path: string\ntype Shown: nothing | shown\n\nplatform Notifications {\n  fn current(path: Path): Shown\n\n" ++
  "  fn clear(path: Path): unit\n    promises current(path) == nothing\n\n" ++
  "  fn fail(path: Path): unit\n    promises current(path) == shown\n    assumes \"replaced\"\n}\n"
#guard formatsAs platformPromises platformPromises
#guard formatsAs
  ("type Path: string\ntype Shown: nothing | shown\nplatform Notifications {\n" ++
   "  fn fail(path: Path): unit\n    promises current(path) == shown\n    assumes \"replaced\"\n" ++
   "  fn clear(path: Path): unit\n    promises current(path) == nothing\n  fn current(path: Path): Shown\n}\n")
  platformPromises
#guard promisesHold platformPromises

end ButtermilkTest.Format
