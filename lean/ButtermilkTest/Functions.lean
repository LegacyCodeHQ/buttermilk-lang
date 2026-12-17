import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Functions

`entry`, functions and calls (notebook: reference/functions): what the checker
accepts, F1–F7, M14, O8 for a function calling itself, U10 and U11, what a call
evaluates to, the layout, and the IR.
-/

namespace ButtermilkTest.Functions

open Buttermilk ButtermilkText

/-- The checker's errors, each an ID, a line and column; or the reading error. -/
def errors (text : String) : List (ErrorId × Nat × Nat) :=
  match parse text with
  | .ok file => (ruleErrors file).map fun e => (e.id, e.position.line, e.position.column)
  | .error e => [(e.id, e.position.line, e.position.column)]

/-- Every error's ID, unused ones included. -/
def all (text : String) : List ErrorId :=
  match parse text with
  | .ok file => (check file).map (·.id)
  | .error e => [e.id]

/-- The calls running a valid file's `main` records, and its exit code. -/
def runs (text : String) : Option (List String × Int) :=
  match parse text with
  | .ok file => if (check file).isEmpty then runMain file else none
  | .error _ => none

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def meters := "type Meters: int\nop Meters: +\n"
def twice := "fn twice(length: Meters): Meters {\n  return length + length\n}\n"
def console := "platform Console {\n  fn print(value: any): unit\n}\n"

-- A function, called with a literal, a sum and another call.
#guard all (meters ++ twice ++ "entry fn main(): ExitCode {\n  let a: Meters = twice(twice(1) + 2)\n" ++
  "  let b: Meters = twice(a)\n  return 0\n}") == [.U6]
#guard runs (console ++ meters ++ twice ++ "entry fn main(): ExitCode needs { Console } {\n" ++
  "  let a: Meters = twice(twice(1) + 2)\n  Console.print(a)\n  return 0\n}") ==
  some (["Console.print(8)"], 0)
-- A function's own values, and one reading a top-level value.
#guard runs (console ++ meters ++ "let base: Meters = 10\n" ++
  "fn add(length: Meters): Meters {\n  let more: Meters = length + 1\n  return more + base\n}\n" ++
  "entry fn main(): ExitCode needs { Console } {\n  let a: Meters = add(2)\n  Console.print(a)\n  return 0\n}") ==
  some (["Console.print(13)"], 0)

-- F1: a function that is no entry point takes something.
#guard errors (meters ++ "fn one(): Meters { return 1 }") == [(.F1, 3, 4)]
-- F2: a parameter twice.
#guard errors (meters ++ "fn f(a: Meters, a: Meters): Meters { return a }") == [(.F2, 3, 17)]
-- F3: a parameter's type, or the result, not declared; a primitive is not a declared type.
#guard errors (meters ++ "fn f(a: Feet): Meters { return 1 }") == [(.F3, 3, 9)]
#guard errors (meters ++ "fn f(a: Meters): int { return a }") == [(.F3, 3, 18), (.O9, 3, 31)]
-- F4: only an entry point needs a contract.
#guard errors (console ++ meters ++ "fn f(a: Meters): Meters needs { Console } {\n  Console.print(a)\n  return a\n}") ==
  [(.F4, 6, 33)]
-- F5: a call to no function, or to an entry point.
#guard errors (meters ++ "let a: Meters = nothing(1)") == [(.F5, 3, 17)]
#guard errors (meters ++ "entry fn start(): Meters { return 1 }\nlet a: Meters = start()") == [(.F5, 4, 17)]
-- F6: too few or too many values.
#guard errors (meters ++ twice ++ "let a: Meters = twice()") == [(.F6, 6, 17)]
#guard errors (meters ++ twice ++ "let a: Meters = twice(1, 2)") == [(.F6, 6, 26)]
-- O9: a call of a function that returns another type.
#guard errors (meters ++ twice ++ "let a: ExitCode = twice(1)") == [(.O9, 6, 19)]
-- F7: two functions, or a function and a value, with one name.
#guard errors (meters ++ twice ++ twice) == [(.F7, 6, 4)]
#guard errors (meters ++ "let twice: Meters = 1\n" ++ twice) == [(.F7, 4, 4)]
-- M14: `main` is an entry point that takes nothing.
#guard errors "fn main(): ExitCode { return 0 }" == [(.M14, 1, 4), (.F1, 1, 4)]
#guard errors (meters ++ "entry fn main(a: Meters): ExitCode { return 0 }") == [(.M14, 3, 10)]
-- O8: no function calls itself, directly or through others.
#guard errors (meters ++ "fn f(a: Meters): Meters { return f(a) }") == [(.O8, 3, 4)]
#guard errors (meters ++ "fn f(a: Meters): Meters { return g(a) }\nfn g(a: Meters): Meters { return f(a) }") ==
  [(.O8, 3, 4)]

-- U10: a function nothing calls; U11: a parameter its body never reads.
#guard all (meters ++ twice) == [.U10]
#guard all (meters ++ "fn f(a: Meters, b: Meters): Meters { return a + a }\n" ++
  "entry fn main(): ExitCode {\n  let x: Meters = f(1, 2)\n  return 0\n}") == [.U11, .U6]
#guard (match parse (meters ++ "fn f(a: Meters, b: Meters): Meters { return a + a }") with
  | .ok file => ((check file).find? (·.id == .U11)).map (·.fix)
  | .error _ => none) == some "remove it"
-- An entry point is used because it is one.
#guard all (meters ++ "entry fn start(a: Meters): Meters { return a + a }") == []

-- F7: a blank line between functions.
#guard formatsAs (meters ++ "fn f(a: Meters): Meters { return a }\nfn g(a: Meters): Meters { return a }")
  (meters ++ "\nfn f(a: Meters): Meters {\n  return a\n}\n\nfn g(a: Meters): Meters {\n  return a\n}\n")

-- The layout: `entry fn` on one line, a call with no space before `(`, and a space
-- after `return`.
#guard formatsAs (meters ++ "fn twice(length:Meters):Meters{return length+length}\nentry  fn main():ExitCode{let a:Meters=twice (1) return 0}")
  (meters ++ "\nfn twice(length: Meters): Meters {\n  return length + length\n}\n\n" ++
    "entry fn main(): ExitCode {\n  let a: Meters = twice(1)\n  return 0\n}\n")

-- The IR has every function, and a call is `apply`.
#guard (match parse (meters ++ twice ++ "entry fn main(): ExitCode {\n  let a: Meters = twice(1)\n  return 0\n}") with
  | .ok file => (IR.lower "f.bm" file).functions.map (·.name) == ["twice", "main"] &&
      ((ButtermilkText.programJson (IR.lower "f.bm" file)).compress.splitOn "\"apply\":\"twice\"").length > 1
  | .error _ => false)

-- `_`: an entry point's parameter it never reads; not another function's (F8), and
-- never read (O5).
#guard (match parse ("type Body: string\nplatform Http {\n  in type Request: (body: Body)\n}\n" ++
    "entry fn ping(_: Request): Body {\n  return \"pong\"\n}\nentry fn main(): ExitCode {\n  return 0\n}") with
  | .ok file => (check file).map (·.id)
  | .error e => [e.id]) == [.U3]
#guard (match parse ("type Body: string\nfn echo(_: Body): Body {\n  return \"x\"\n}\n" ++
    "entry fn main(): ExitCode {\n  return 0\n}") with
  | .ok file => ((check file).map (·.id)).contains .F8
  | .error _ => false)
#guard (match parse ("type Body: string\nplatform Http {\n  in type Request: (body: Body)\n}\n" ++
    "entry fn ping(_: Request): Request {\n  return _\n}\nentry fn main(): ExitCode {\n  return 0\n}") with
  | .ok file => ((check file).map (·.id)).contains .O5
  | .error _ => false)

end ButtermilkTest.Functions
