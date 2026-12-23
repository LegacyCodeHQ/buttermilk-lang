import Buttermilk
import ButtermilkText
import ButtermilkTest.Rules

/-!
# What nothing uses

U1–U13: every declaration is used by another declaration or by an entry point,
and a program has one (notebook: reference/effects#unused). Only what nothing uses is reported, one step at a time.
-/

namespace ButtermilkTest.Unused

open Buttermilk ButtermilkText

/-- Each error's ID and the name it is at. -/
def unused (text : String) : List (ErrorId × String) :=
  match parseProgram (withProcess text) with
  | .ok file => (check file).map fun e => (e.id, match e.found with | .text t => t | _ => "")
  | .error _ => [(.P1, "not read")]

/-- `main` printing `v`, with `body` before it, and `Console` declared after it. -/
def printing (body : String) (v : String) : String :=
  s!"entry fn main(): ExitCode needs \{ Console } \{\n{body}  Console.print({v})\n  return 0\n}" ++
    "\nplatform Console {\n  fn print(value: any): unit\n}"

-- An empty file declares nothing, and has no entry point (U13).
#guard unused "" == [(.U13, "")]
-- U13 points just after the file's last word, on its last line that holds one.
#guard (match parseProgram "type Meters: int\nlet a: Meters = 1\n\n" with
  | .ok file => (check file).getLast?.map fun e => (e.id, e.position.line, e.position.column)
  | .error _ => none) == some (.U13, 2, 18)

-- U4, then U1 at the next run: `a` is unused, and `Meters` is used by `a`.
#guard unused "type Meters: int\nlet a: Meters = 1\nentry fn main(): ExitCode { return 0 }" ==
  [(.U4, "a")]
#guard unused "type Meters: int\nentry fn main(): ExitCode { return 0 }" == [(.U1, "Meters")]

-- A file without `main`: what nothing uses, and only that.
#guard unused "type Meters: int\nlet a: Meters = 1" == [(.U4, "a"), (.U13, "")]

-- Everything used: a type by a value, a value by `main`.
#guard unused ("type Meters: int\nlet a: Meters = 1\n" ++ printing "" "a") == []

-- U2: a choice no value is written with.
#guard unused ("type Light: on | off\nlet l: Light = on\n" ++ printing "" "l") == [(.U2, "off")]
#guard unused ("type Light: on | off\nlet l: Light = on\nlet m: Light = off\n" ++
  printing "  Console.print(m)\n" "l") == []

-- U3: a part nothing reads; printing reads every part, nested ones too.
#guard unused ("type Meters: int\ntype Point: (x: Meters, y: Meters)\nlet p: Point = (x = 1, y = 2)\n" ++
  printing "" "p.x") == [(.U3, "y")]
#guard unused ("type Meters: int\ntype Point: (x: Meters, y: Meters)\n" ++
  "type Line: (start: Point, end: Point)\nlet l: Line = (start = (x = 0, y = 0), end = (x = 1, y = 1))\n" ++
  printing "" "l") == []
#guard unused ("type Meters: int\ntype Shape: circle(radius: Meters) | dot\n" ++
  "let s: Shape = circle(radius = 1)\nlet d: Shape = dot\n" ++ printing "  Console.print(d)\n" "s") == []

-- U3: an entry point's result is read by its caller, every part of it, through choices,
-- lists and types of their own type.
#guard unused "type Day: int\ntype Pair: (a: Day, b: Day)\nentry fn pair(day: Day): Pair {\n  return (a = day, b = day)\n}" == []
#guard unused ("type Day: int\ntype Slack: noWait | spare(days: Day)\ntype Slacks: list<Slack>\ntype Report: (slacks: Slacks)\n" ++
  "entry fn report(day: Day): Report {\n  return (slacks = [noWait, spare(days = day)])\n}") == []
#guard unused ("type Day: int\ntype Tree: leaf | node(day: Day, left: Tree, right: Tree)\n" ++
  "entry fn tree(day: Day): Tree {\n  return node(day = day, left = leaf, right = leaf)\n}") == []
-- Its choices still need a source (U2): the caller reads the result, it does not make it.
#guard unused "type Day: int\ntype Slack: noWait | spare(days: Day)\nentry fn slack(day: Day): Slack {\n  return spare(days = day)\n}" ==
  [(.U2, "noWait")]
-- What an entry point receives, and what another function returns, must still be read.
#guard unused "type Day: int\ntype Pair: (a: Day, b: Day)\nentry fn first(pair: Pair): Day {\n  return pair.a\n}" ==
  [(.U3, "b")]
#guard unused ("type Day: int\ntype Pair: (a: Day, b: Day)\nfn pair(day: Day): Pair {\n  return (a = day, b = day)\n}\n" ++
  "entry fn first(day: Day): Day {\n  let both: Pair = pair(day)\n  return both.a\n}") == [(.U3, "b")]

-- A type of a part of its own type is not used by itself.
#guard unused ("type Meters: int\ntype Path: step(rest: Path) | end\n") ==
  [(.U1, "Meters"), (.U1, "Path"), (.U2, "step"), (.U2, "end"), (.U3, "rest"), (.U13, "")]

-- U5: an operation nothing uses; each on an `op` line on its own.
#guard unused ("type Meters: int\nop Meters: +, -\nlet a: Meters = 1 + 2\n" ++ printing "" "a") ==
  [(.U5, "-")]

-- U6: a value `main` declares and nothing after it uses.
#guard unused "type Meters: int\nentry fn main(): ExitCode {\n  let a: Meters = 1\n  return 0\n}" ==
  [(.U6, "a")]
-- Used by `return`.
#guard unused "entry fn main(): ExitCode {\n  let code: ExitCode = 3\n  return code\n}" == []

-- U7: a parameter the result does not use; `_` is for one it never uses.
def point := "type Meters: int\nop Meters: +\ntype Point: (x: Meters, y: Meters)\n"
def usePoint := "let p: Point = (x = 1, y = 2) + (x = 3, y = 4)\n" ++ printing "" "p"
#guard unused (point ++ "op Point: + (p, q) = p\n" ++ usePoint) == [(.U5, "+"), (.U7, "q")]
#guard unused (point ++ "op Point: + (p, _) = (x = p.x + p.x, y = p.y)\n" ++ usePoint) == []
#guard unused (point ++ "op Point: + (_, _) = (x = 1, y = 2)\n" ++ usePoint) == [(.U5, "+")]
#guard (match parseProgram (point ++ "op Point: + (p, q) = p\n" ++ usePoint) with
  | .ok file => ((check file).find? (·.id == .U7)).map (·.fix)
  | .error _ => none) == some "rename it to `_`"

-- O5: `_` is never read.
#guard unused (point ++ "op Point: + (p, _) = (x = p.x + _.x, y = p.y)\n" ++ usePoint) ==
  [(.O5, "_")]

-- U8: a contract nothing needs; U9: an operation nothing calls. A contract's
-- parameter types are used by it.
#guard unused "platform Console {\n  fn print(value: any): unit\n}" ==
  [(.U8, "Console"), (.U9, "print"), (.U13, "")]
#guard unused ("type Meters: int\nlet a: Meters = 1\nplatform Log {\n  fn write(size: Meters): unit\n" ++
  "  fn flush(): unit\n}\nentry fn main(): ExitCode needs { Log } { Log.write(a) return 0 }") == [(.U9, "flush")]
#guard unused "type Meters: int\nplatform Log {\n  fn write(size: Meters): unit\n}" ==
  [(.U8, "Log"), (.U9, "write"), (.U13, "")]

-- A built-in type is never unused.
#guard unused "entry fn main(): ExitCode { return 0 }" == []

-- A list type uses its item type.
#guard unused ("type Name: string\ntype Names: list<Name>\nlet n: Names = [\"Ada\"]\n" ++ printing "" "n") == []

end ButtermilkTest.Unused
