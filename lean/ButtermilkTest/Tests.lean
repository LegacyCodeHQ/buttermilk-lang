import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Tests

`test name { … }` (notebook: reference/tests): what reads, X1–X3, what a test may
do that a program may not (B2, F5), what it uses, and the layout.
-/

namespace ButtermilkTest.Tests

open Buttermilk ButtermilkText

/-- Every error's ID and where, unused ones included; or the reading error. -/
def all (text : String) : List (ErrorId × Nat × Nat) :=
  match parseProgram (withProcess text) with
  | .ok file => (check file).map fun e => (e.id, e.position.line, e.position.column)
  | .error e => [(e.id, e.position.line, e.position.column)]

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def echo := "type Status: int\ntype Body: string\n\n" ++
  "platform Http {\n  in type Request: (body: Body)\n  out type Response: (status: Status, body: Body)\n}\n\n" ++
  "entry fn handle(request: Request): Response {\n  return (status = 200, body = request.body)\n}\n\n" ++
  "entry fn main(): ExitCode {\n  return 0\n}\n"

-- A test makes what comes in, and calls an entry point; its `let`s are used.
#guard all (echo ++ "test hello {\n  let greeting: Request = (body = \"hi\")\n  handle(greeting)\n}") == []
#guard all (echo ++ "test hello {\n  handle((body = \"hi\"))\n}") == []
-- A test may share a name with a function.
#guard all (echo ++ "test handle {\n  handle((body = \"hi\"))\n}") == []

-- X1: two tests share a name.
#guard all (echo ++ "test a {\n  handle((body = \"1\"))\n}\ntest a {\n  handle((body = \"2\"))\n}") ==
  [(.X1, 19, 6)]
-- X2: no call, two calls, a call to a function that is no entry point.
#guard all (echo ++ "test a {\n}") == [(.X2, 16, 6)]
#guard all (echo ++ "test a {\n  handle((body = \"1\"))\n  handle((body = \"2\"))\n}") == [(.X2, 18, 3)]
#guard all ("type Body: string\nfn twice(b: Body): Body {\n  return b\n}\n" ++
  "entry fn main(): ExitCode {\n  return 0\n}\ntest a {\n  twice(\"x\")\n}") ==
  [(.X2, 9, 3), (.U10, 2, 4)]
-- A test calls `main` as any entry point.
#guard all (echo ++ "test a {\n  main()\n}") == []
-- F5: a test calls a declared function.
#guard all (echo ++ "test a {\n  nothing()\n}") == [(.F5, 17, 3)]
-- F5 and B2 outside a test.
#guard all (echo ++ "let r: Request = (body = \"x\")") |>.any (·.1 == .B2)

-- What only a test uses is unused; a `let` after the call is used by nothing.
#guard all (echo ++ "let sample: Body = \"hi\"\ntest a {\n  handle((body = sample))\n}") ==
  [(.U4, 16, 5)]
#guard all (echo ++ "test a {\n  handle((body = \"x\"))\n  let late: Body = \"z\"\n}") == [(.U6, 18, 7)]

-- P28: a test holds `let`s and calls.
#guard all (echo ++ "test a {\n  return 0\n}") == [(.P28, 17, 3)]
-- `test` is a keyword.
#guard all "let test: ExitCode = 0" == [(.P11, 1, 5)]

-- The layout: each line on its own, a blank line between tests.
#guard formatsAs "test a { handle((body = \"1\")) }\ntest b { let x: Body = \"2\" handle((body = x)) }"
  "test a {\n  handle((body = \"1\"))\n}\n\ntest b {\n  let x: Body = \"2\"\n  handle((body = x))\n}\n"

-- The reference runs each test: its call, each call to a contract, what it returns.
def recorded (text : String) : List (String × Option (List String)) :=
  match parseProgram (withProcess text) with
  | .ok file => IR.runTestsIR (IR.lower "echo.bm" file)
  | .error _ => []

#guard recorded ("platform Console {\n  fn print(value: any): unit\n}\n" ++
  "type Status: int\ntype Body: string\n" ++
  "platform Http {\n  in type Request: (body: Body)\n  out type Response: (status: Status, body: Body)\n}\n" ++
  "entry fn handle(request: Request): Response needs { Console } {\n  Console.print(request)\n" ++
  "  return (status = 200, body = request.body)\n}\n" ++
  "entry fn main(): ExitCode {\n  return 0\n}\n" ++
  "test hello {\n  let greeting: Request = (body = \"hi\")\n  handle(greeting)\n}") ==
  [("hello", some ["test hello", "  handle((body = \"hi\"))", "  Console.print((body = \"hi\"))",
    "  returns (status = 200, body = \"hi\")"])]

end ButtermilkTest.Tests
