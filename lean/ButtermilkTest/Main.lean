import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# `main`

`fn main`, its needs, its steps and its exit code (notebook: reference/effects):
what reads, what the checker accepts, the errors M1–M12 and P17–P22, the layout,
and what running it prints.
-/

namespace ButtermilkTest.Main

open Buttermilk ButtermilkText

/-- The checker's errors, each an ID, a line and column, and what was found; or the
reading error. -/
def errors (text : String) : List (ErrorId × Nat × Nat × Found) :=
  match parse text with
  | .ok file => (ruleErrors file).map fun e => (e.id, e.position.line, e.position.column, e.found)
  | .error e => [(e.id, e.position.line, e.position.column, e.found)]

/-- The IDs of the checker's errors, or the reading error's. -/
def checks (text : String) : List ErrorId := (errors text).map (·.1)

/-- What running a valid file's `main` prints, and its exit code. -/
def runs (text : String) : Option (List String × Int) :=
  match parse text with
  | .ok file => if (check file).isEmpty then runMain file else none
  | .error _ => none

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def meters := "type Meters: int\nop Meters: +\nlet a: Meters = 3\n"

-- Accepted: needs, values of `main`'s own, prints, an exit code.
#guard checks (meters ++ "fn main(): ExitCode needs { Console } {\n  let total: Meters = a + 1\n" ++
  "  Console.print(total)\n  return 0\n}") == []
-- Accepted: no needs, nothing printed.
#guard checks "fn main(): ExitCode { return 3 }" == []
-- Accepted by every rule but U1–U7 (Unused.lean): a file without `main`.
#guard checks meters == []
-- Accepted: a value of `main`'s own hides a top-level one.
#guard checks (meters ++ "fn main(): ExitCode needs { Console } {\n  let a: Meters = 9\n" ++
  "  Console.print(a)\n  return 0\n}") == []

-- Running: lines in order, the hiding value, parts, and the exit code.
#guard runs (meters ++ "fn main(): ExitCode needs { Console } {\n  Console.print(a)\n" ++
  "  let a: Meters = 8 + 1\n  Console.print(a)\n  return 7\n}") == some (["3", "9"], 7)
#guard runs ("type Meters: int\ntype Point: (x: Meters, y: Meters)\nlet p: Point = (x = 1, y = 2)\n" ++
  "fn main(): ExitCode needs { Console } { Console.print(p) Console.print(p.y) return 0 }") ==
  some (["(x = 1, y = 2)", "2"], 0)

-- M1: a function other than `main`.
#guard errors "fn start(): ExitCode { return 0 }" == [(.M1, 1, 4, .text "start")]
-- M2: a second `main`, at its name.
#guard errors "fn main(): ExitCode { return 0 }\nfn main(): ExitCode { return 0 }" ==
  [(.M2, 2, 4, .text "main")]
-- M3: a result other than `ExitCode`.
#guard errors (meters ++ "fn main(): Meters { return 0 }") == [(.M3, 4, 12, .text "Meters")]
-- M4: a need, or a call, that is no service.
#guard checks "fn main(): ExitCode needs { Clock } { return 0 }" == [.M4, .M7]
#guard checks "fn main(): ExitCode needs { Console } { Clock.print(a) Console.print(a) return 0 }" ==
  [.M4, .O6, .O6]
-- M5: a need twice.
#guard checks (meters ++ "fn main(): ExitCode needs { Console, Console } { Console.print(a) return 0 }") ==
  [.M5]
-- M6: a call to a service `main` does not need.
#guard errors (meters ++ "fn main(): ExitCode { Console.print(a) return 0 }") ==
  [(.M6, 4, 23, .text "Console")]
-- M7: a need `main` never uses.
#guard errors "fn main(): ExitCode needs { Console } { return 0 }" == [(.M7, 1, 29, .text "Console")]
-- M8: an operation the service does not have.
#guard checks (meters ++ "fn main(): ExitCode needs { Console } { Console.read(a) return 0 }") == [.M8]
-- M9: printing a literal or a sum.
#guard checks (meters ++ "fn main(): ExitCode needs { Console } { Console.print(3) return 0 }") == [.M9]
#guard checks (meters ++ "fn main(): ExitCode needs { Console } { Console.print(a + a) return 0 }") ==
  [.M9]
-- M10: a value used before `main` declares it; O6 when nothing declares it.
#guard errors ("type Meters: int\nfn main(): ExitCode needs { Console } {\n  Console.print(total)\n" ++
  "  let total: Meters = 4\n  return 0\n}") == [(.M10, 3, 17, .text "total")]
#guard checks "fn main(): ExitCode needs { Console } { Console.print(total) return 0 }" == [.O6]
-- M11: a value `main` declares twice.
#guard errors ("type Meters: int\nfn main(): ExitCode {\n  let x: Meters = 1\n  let x: Meters = 2\n" ++
  "  return 0\n}") == [(.M11, 4, 7, .text "x")]
-- M12: a type named as a built-in.
#guard errors "type ExitCode: int" == [(.M12, 1, 6, .text "ExitCode")]
#guard checks "type Console: int\ntype Unit: int" == [.M12, .M12]
-- What `main` returns is a value of `ExitCode`, an `int`: any `int`, a value of
-- `ExitCode`, or one of `main`'s own; a value of another type is not.
#guard checks "fn main(): ExitCode { return 256 }" == []
#guard checks "fn main(): ExitCode { return -1 }" == []
#guard checks "let code: ExitCode = 3\nfn main(): ExitCode { return code }" == []
#guard checks "fn main(): ExitCode {\n  let code: ExitCode = 4\n  return code\n}" == []
#guard checks (meters ++ "fn main(): ExitCode { return a }") == [.O9]
#guard checks "fn main(): ExitCode { return 2147483648 }" == [.V5]
#guard runs "fn main(): ExitCode {\n  let code: ExitCode = 4\n  return code\n}" == some ([], 4)

-- Reading errors.
#guard errors "fn main: ExitCode { return 0 }" == [(.P17, 1, 8, .text ":")]
#guard errors "fn main() ExitCode { return 0 }" == [(.P3, 1, 11, .text "ExitCode")]
#guard errors "fn main(): ExitCode needs Console { return 0 }" == [(.P18, 1, 27, .text "Console")]
#guard errors "fn main(): ExitCode needs { } { return 0 }" == [(.P18, 1, 29, .text "}")]
#guard errors "fn main(): ExitCode return 0" == [(.P19, 1, 21, .text "return")]
#guard errors "fn main(): ExitCode { Console print(a) return 0 }" == [(.P21, 1, 31, .text "print")]
#guard errors "fn main(): ExitCode { return 0" == [(.P22, 1, 31, .endOfFile)]
#guard errors "fn main(): ExitCode { 3 }" == [(.P21, 1, 25, .text "}")]
#guard errors "let return: Meters = 1" == [(.P11, 1, 5, .text "return")]

-- The layout: one step per line, indented two spaces; `}` on its own line.
#guard formatsAs ("type Meters: int\nlet a: Meters = 3\nfn main():ExitCode needs{Console}{let b: Meters=a\n" ++
    "Console.print(b) Console.print(a) return 0}\nlet c: Meters = a")
  ("type Meters: int\n\nlet a: Meters = 3\n\nfn main(): ExitCode needs { Console } {\n" ++
    "  let b: Meters = a\n  Console.print(b)\n  Console.print(a)\n  return 0\n}\n\nlet c: Meters = a\n")
#guard formatsAs "fn main(): ExitCode {return 0}" "fn main(): ExitCode {\n  return 0\n}\n"

end ButtermilkTest.Main
