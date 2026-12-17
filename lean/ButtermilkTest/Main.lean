import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# `main`

`fn main`, its needs, its steps and its exit code (notebook: reference/effects):
what reads, what the checker accepts, the errors M1–M14, C1–C5 and P17–P23, the
layout, and what running its tests records. The exit code is the program's own
type: each text here declares `platform Process { out type ExitCode: int }` after
it, unless it declares `Process` itself.
-/

namespace ButtermilkTest.Main

open Buttermilk ButtermilkText

/-- `Process`, declared after the rest, so positions above it do not move. -/
def process := "\nplatform Process {\n  out type ExitCode: int\n}\n"

/-- The text, with `Process` declared after it unless it declares it. -/
def withProcess (text : String) : String :=
  if (text.splitOn "platform Process").length > 1 then text else text ++ process

/-- The checker's errors, each an ID, a line and column, and what was found; or the
reading error. -/
def errors (text : String) : List (ErrorId × Nat × Nat × Found) :=
  match parseProgram (withProcess text) with
  | .ok file => (ruleErrors file).map fun e => (e.id, e.position.line, e.position.column, e.found)
  | .error e => [(e.id, e.position.line, e.position.column, e.found)]

/-- The IDs of the checker's errors, or the reading error's. -/
def checks (text : String) : List ErrorId := (errors text).map (·.1)

/-- What running a valid file's tests records. -/
def records (text : String) : Option (List String) :=
  match parseProgram (withProcess text) with
  | .ok file =>
    if (checkAll file).isEmpty then
      some ((IR.runTestsIR (IR.lower "" file)).flatMap fun (_, r) => r.getD ["does not run"])
    else none
  | .error _ => none

/-- A test that runs `main`, given nothing. -/
def runsMain := "\ntest runs {\n  main()\n}\n"

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def meters := "type Meters: int\nop Meters: +\nlet a: Meters = 3\n"

/-- `Console`, declared after the rest, so positions above it do not move. -/
def console := "\nplatform Console {\n  fn print(value: any): unit\n}\n"

/-- The text, with `Console` declared after it. -/
def withConsole (text : String) : String := text ++ console

-- Accepted: needs, values of `main`'s own, calls, an exit code.
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } {\n  let total: Meters = a + 1\n" ++
  "  Console.print(total)\n  return 0\n}")) == []
-- Accepted: no needs, no calls.
#guard checks "entry fn main(): ExitCode { return 3 }" == []
-- Accepted by every rule but U1–U9 (Unused.lean): a file without `main`.
#guard checks meters == []
-- Accepted: a value of `main`'s own hides a top-level one.
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } {\n  let a: Meters = 9\n" ++
  "  Console.print(a)\n  return 0\n}")) == []

-- A test runs `main`, recording each call in order, with the hiding value, parts,
-- and what it returns.
#guard records (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } {\n  Console.print(a)\n" ++
  "  let a: Meters = 8 + 1\n  Console.print(a)\n  return 7\n}" ++ runsMain)) ==
  some ["test runs", "  main()", "  Console.print(3)", "  Console.print(9)", "  returns 7"]
#guard records (withConsole ("type Meters: int\ntype Point: (x: Meters, y: Meters)\nlet p: Point = (x = 1, y = 2)\n" ++
  "entry fn main(): ExitCode needs { Console } { Console.print(p) Console.print(p.y) return 0 }" ++ runsMain)) ==
  some ["test runs", "  main()", "  Console.print((x = 1, y = 2))", "  Console.print(2)", "  returns 0"]
-- Several values, of declared types or `any`, and none.
def log := "type Meters: int\nlet a: Meters = 3\nplatform Log {\n  fn write(size: Meters, note: any): unit\n" ++
  "  fn flush(): unit\n}\n"
#guard records (log ++ "entry fn main(): ExitCode needs { Log } { Log.write(a, a) Log.flush() return 0 }" ++
  runsMain) == some ["test runs", "  main()", "  Log.write(3, 3)", "  Log.flush()", "  returns 0"]

-- F1: a function that is no entry point takes something.
#guard errors "fn start(): ExitCode { return 0 }" == [(.F1, 1, 4, .text "start")]
-- M2: a second `main`, at its name.
#guard errors "entry fn main(): ExitCode { return 0 }\nentry fn main(): ExitCode { return 0 }" ==
  [(.M2, 2, 10, .text "main")]
-- M3: a result that is no `out` platform type stored as `int`.
#guard errors (meters ++ "entry fn main(): Meters { return 0 }") == [(.M3, 4, 18, .text "Meters")]
#guard checks "platform Process {\n  in type Code: int\n}\nentry fn main(): Code { return 0 }" == [.M3, .B2]
#guard checks "type Text: string\nplatform Process {\n  out type Code: Text\n}\nentry fn main(): Code { return 0 }" ==
  [.T1, .M3, .V5]
-- Any name will do: `Status`, `in out` too.
#guard checks "platform Process {\n  in out type Status: int\n}\nentry fn main(): Status { return 0 }" == []
-- M14: `main` takes at most one parameter, of a type the program declares.
#guard checks "entry fn main(a: ExitCode, b: ExitCode): ExitCode { return a }" == [.M14]
#guard checks ("type Argument: string\nplatform Process {\n  in type Arguments: list<Argument>\n" ++
  "  out type ExitCode: int\n}\nentry fn main(arguments: Arguments): ExitCode { return 0 }") == []
#guard checks "fn main(code: ExitCode): ExitCode { return code }" == [.M14]
-- A test gives `main` its arguments, and B2 keeps `main` from making them.
def arguments := "type Argument: string\nplatform Process {\n  in type Arguments: list<Argument>\n" ++
  "  out type ExitCode: int\n}\n"
#guard records (withConsole (arguments ++ "entry fn main(arguments: Arguments): ExitCode needs { Console } {\n" ++
  "  Console.print(arguments)\n  return 0\n}\ntest build {\n  main([\"build\"])\n}\n")) ==
  some ["test build", "  main([\"build\"])", "  Console.print([\"build\"])", "  returns 0"]
#guard checks (arguments ++ "entry fn main(): ExitCode {\n  let none: Arguments = []\n  return 0\n}") == [.B2]
#guard checks (arguments ++ "platform Clock {\n  in type Seconds: int\n}\n" ++
  "entry fn main(): ExitCode {\n  let s: Seconds = 3\n  return 0\n}") == [.B2]
-- M4: a need, or a call, that names no declared contract; `Console` is not built in.
#guard checks "entry fn main(): ExitCode needs { Clock } { return 0 }" == [.M4, .M7]
#guard checks (meters ++ "entry fn main(): ExitCode needs { Console } { Console.print(a) return 0 }") == [.M4, .M4]
#guard checks (withConsole "entry fn main(): ExitCode needs { Console } { Clock.print(a) Console.print(a) return 0 }") ==
  [.M4, .O6]
-- M5: a need twice.
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console, Console } { Console.print(a) return 0 }")) ==
  [.M5]
-- M6: a call to a contract `main` does not need.
#guard errors (withConsole (meters ++ "entry fn main(): ExitCode { Console.print(a) return 0 }")) ==
  [(.M6, 4, 29, .text "Console")]
-- M7: a need `main` never uses.
#guard errors (withConsole "entry fn main(): ExitCode needs { Console } { return 0 }") == [(.M7, 1, 35, .text "Console")]
-- M8: an operation the contract does not have.
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } { Console.read(a) return 0 }")) == [.M8]
-- M9: a literal or a sum; too few or too many values; a value of another type.
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } { Console.print(3) return 0 }")) == [.M9]
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } { Console.print(a + a) return 0 }")) ==
  [.M9]
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } { Console.print(a, a) return 0 }")) ==
  [.M9]
#guard checks (withConsole (meters ++ "entry fn main(): ExitCode needs { Console } { Console.print() return 0 }")) ==
  [.M9]
#guard checks (log ++ "let c: ExitCode = 1\nentry fn main(): ExitCode needs { Log } { Log.write(c, a) Log.flush() return 0 }") ==
  [.M9]
-- M10: a value used before `main` declares it; O6 when nothing declares it.
#guard errors (withConsole ("type Meters: int\nentry fn main(): ExitCode needs { Console } {\n  Console.print(total)\n" ++
  "  let total: Meters = 4\n  return 0\n}")) == [(.M10, 3, 17, .text "total")]
#guard checks (withConsole "entry fn main(): ExitCode needs { Console } { Console.print(total) return 0 }") == [.O6]
-- M11: a value `main` declares twice.
#guard errors ("type Meters: int\nentry fn main(): ExitCode {\n  let x: Meters = 1\n  let x: Meters = 2\n" ++
  "  return 0\n}") == [(.M11, 4, 7, .text "x")]
-- M12: a type named as a built-in. None is built in now: `Count` is the standard
-- library's, and `Console` and `ExitCode` are the program's.
#guard errors "type Count: int" == []
#guard checks "type Console: int\ntype Unit: int" == []
-- What `main` returns is a value of `ExitCode`, an `int`: any `int`, a value of
-- `ExitCode`, or one of `main`'s own; a value of another type is not.
#guard checks "entry fn main(): ExitCode { return 256 }" == []
#guard checks "entry fn main(): ExitCode { return -1 }" == []
#guard checks "let code: ExitCode = 3\nentry fn main(): ExitCode { return code }" == []
#guard checks "entry fn main(): ExitCode {\n  let code: ExitCode = 4\n  return code\n}" == []
#guard checks (meters ++ "entry fn main(): ExitCode { return a }") == [.O9]
#guard checks "entry fn main(): ExitCode { return 2147483648 }" == [.V5]
#guard records ("entry fn main(): ExitCode {\n  let code: ExitCode = 4\n  return code\n}" ++ runsMain) ==
  some ["test runs", "  main()", "  returns 4"]

-- C1: a platform named as a type, or another platform.
#guard errors "type Meters: int\nplatform Meters { fn ping(): unit }" == [(.C1, 2, 10, .text "Meters")]
#guard checks "platform Unit { fn ping(): unit }\nplatform Count { fn ping(): unit }" == []
#guard errors "platform Log { fn ping(): unit }\nplatform Log { fn ping(): unit }" == [(.C1, 2, 10, .text "Log")]
-- T3 and V1: a platform's name is a type's; an operation's and a parameter's are values'.
#guard checks "platform log { fn ping(): unit }" == [.T3]
#guard checks "platform Log {\n  fn Write(Value: any): unit\n}" == [.V1, .V1]
-- C2: an operation twice.
#guard errors "platform Log {\n  fn write(): unit\n  fn write(): unit\n}" == [(.C2, 3, 6, .text "write")]
-- C3: a parameter twice.
#guard errors "platform Log {\n  fn write(a: any, a: any): unit\n}" == [(.C3, 2, 20, .text "a")]
-- C4: an operation returning other than `unit`.
#guard errors "platform Log {\n  fn write(): int\n}" == [(.C4, 2, 15, .text "int")]
-- C5: a parameter's type that is neither `any` nor declared.
#guard errors "platform Log {\n  fn write(a: Meters): unit\n}" == [(.C5, 2, 15, .text "Meters")]
#guard checks "platform Log {\n  fn write(a: ExitCode, b: any): unit\n}" == []

-- B3 and B4: `any` and `unit` only in a contract's operations.
#guard checks "type Nothing: unit" == [.B4]
#guard checks "type Anything: any" == [.B3]
#guard checks "type Box: (inside: any)" == [.B3]
#guard checks "let a: unit = 1" == [.B4]
#guard checks "entry fn main(): unit { return 0 }" == [.B4, .B4, .V5]
#guard checks "platform Log {\n  fn write(a: unit): any\n}" == [.B4, .B3]
#guard (match parseProgram "type Nothing: unit" with
  | .ok file => (check file).head?.map (·.fix)
  | .error _ => none) == some "a declared type"

-- Reading errors.
#guard errors "fn main: ExitCode { return 0 }" == [(.P17, 1, 8, .text ":")]
#guard errors "entry fn main() ExitCode { return 0 }" == [(.P3, 1, 17, .text "ExitCode")]
#guard errors "entry fn main(): ExitCode needs Console { return 0 }" == [(.P18, 1, 33, .text "Console")]
#guard errors "entry fn main(): ExitCode needs { } { return 0 }" == [(.P18, 1, 35, .text "}")]
#guard errors "entry fn main(): ExitCode return 0" == [(.P19, 1, 27, .text "return")]
#guard errors "entry fn main(): ExitCode { Console print(a) return 0 }" == [(.P21, 1, 37, .text "print")]
#guard errors "entry fn main(): ExitCode { Console.print(a b) return 0 }" == [(.P21, 1, 45, .text "b")]
-- (`Process`, declared after it, is what `}` is expected before.)
#guard errors "entry fn main(): ExitCode { return 0" == [(.P22, 2, 1, .text "platform")]
#guard errors "entry fn main(): ExitCode { 3 }" == [(.P21, 1, 31, .text "}")]
#guard errors "let return: Meters = 1" == [(.P11, 1, 5, .text "return")]
#guard errors "let platform: Meters = 1" == [(.P11, 1, 5, .text "platform")]
#guard errors "platform Log fn write(): unit" == [(.P23, 1, 14, .text "fn")]
#guard errors "platform Log { let a: Meters = 1 }" == [(.P23, 1, 16, .text "let")]
#guard errors "platform Log { fn write(a any): unit }" == [(.P3, 1, 27, .text "any")]
#guard errors "platform Log { fn write(a: any b: any): unit }" == [(.P14, 1, 32, .text "b")]
#guard errors "platform Log { fn write(a: any) unit }" == [(.P3, 1, 33, .text "unit")]

-- The layout: one step per line, indented two spaces; `}` on its own line; a
-- contract's operations likewise.
#guard formatsAs ("type Meters: int\nlet a: Meters = 3\nentry fn main():ExitCode needs{Console}{let b: Meters=a\n" ++
    "Console.print(b) Console.print(a , b) return 0}\nlet c: Meters = a")
  ("type Meters: int\n\nlet a: Meters = 3\n\nentry fn main(): ExitCode needs { Console } {\n" ++
    "  let b: Meters = a\n  Console.print(b)\n  Console.print(a, b)\n  return 0\n}\n\nlet c: Meters = a\n")
#guard formatsAs "entry fn main(): ExitCode {return 0}" "entry fn main(): ExitCode {\n  return 0\n}\n"
#guard formatsAs "platform Log{fn write(a:any,b : Meters):unit fn flush( ):unit}\ntype Meters: int"
  "platform Log {\n  fn write(a: any, b: Meters): unit\n  fn flush(): unit\n}\n\ntype Meters: int\n"

end ButtermilkTest.Main
