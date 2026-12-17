import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Operations that return a value, and answers in tests

`let user: User = Users.find(id)` and `Users.find(7) returns …` (notebook:
reference/contracts): C4, O9, M15, X2, X4–X6, U12, P28, the layout and the record.
-/

namespace ButtermilkTest.Answers

open Buttermilk ButtermilkText

/-- Every error's ID and where, those running tests finds included. -/
def all (text : String) : List (ErrorId × Nat × Nat) :=
  match parseProgram (withProcess text) with
  | .ok file => (checkAll file).map fun e => (e.id, e.position.line, e.position.column)
  | .error e => [(e.id, e.position.line, e.position.column)]

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def users := "type UserId: int\ntype Name: string\ntype Status: int\ntype User: (name: Name)\n\n" ++
  "platform Users {\n  fn find(id: UserId): User\n}\n\n" ++
  "platform Http {\n  in type Request: (id: UserId)\n  out type Response: (status: Status, body: Name)\n}\n\n" ++
  "entry fn handle(request: Request): Response needs { Users } {\n" ++
  "  let user: User = Users.find(request.id)\n  return (status = 200, body = user.name)\n}\n\n" ++
  "entry fn main(): ExitCode {\n  return 0\n}\n\n"

def answered := "test known {\n  let ada: User = (name = \"Ada\")\n  Users.find(7) returns ada\n  handle((id = 7))\n}"

-- An operation returns a declared type; a `let` takes its answer; a test gives it.
#guard all (users ++ answered) == []

-- M16: an answer is taken, or dropped with `let _`; `_` is no value nothing uses.
#guard all (users.replace "  let user: User = Users.find(request.id)\n"
  "  Users.find(request.id)\n  let user: User = Users.find(request.id)\n" ++ answered) == [(.M16, 16, 3)]
#guard all (users.replace "  let user: User = Users.find(request.id)\n"
  "  let _: User = Users.find(request.id)\n  let user: User = Users.find(request.id)\n" ++ answered) == []

-- C4: an operation returns `unit` or a declared type.
#guard all "platform Clock {\n  fn now(): Millis\n}" |>.any (·.1 == .C4)
-- O9: what a call answers is a value of the `let`'s type.
#guard all ("type Name: string\ntype User: (name: Name)\nplatform Users {\n  fn find(name: Name): User\n}\n" ++
  "entry fn main(): ExitCode {\n  return 0\n}\n" ++
  "platform Http {\n  in type Request: (name: Name)\n}\n" ++
  "entry fn handle(request: Request): Name needs { Users } {\n  let n: Name = Users.find(request.name)\n  return n\n}")
  |>.any (·.1 == .O9)
-- `main` asks for a value as any entry point does, and its test answers.
#guard all ("type Name: string\ntype User: (name: Name)\nplatform Users {\n  fn find(name: Name): User\n}\n" ++
  "let me: Name = \"a\"\nentry fn main(): ExitCode needs { Users } {\n  let u: User = Users.find(me)\n" ++
  "  return 0\n}\ntest runs {\n  let ada: User = (name = \"Ada\")\n  Users.find(\"a\") returns ada\n  main()\n}") ==
  [(.U3, 2, 13), (.U6, 8, 7)]

-- X5: an operation that returns nothing takes no answer.
#guard all (users ++ "platform Console {\n  fn print(value: any): unit\n}\n" ++
  "test known {\n  Console.print(\"x\") returns \"x\"\n  handle((id = 7))\n}") |>.any (·.1 == .X5)
-- X2: an answer comes before the call.
#guard all (users ++ "test known {\n  handle((id = 7))\n  Users.find(7) returns (name = \"Ada\")\n}")
  |>.any (·.1 == .X2)
-- P28: a test asks for nothing itself.
#guard all (users ++ "test known {\n  let u: User = Users.find(7)\n  handle((id = 7))\n}") == [(.P28, 25, 17)]

-- A keyword is no platform's name, in an answer or a `let`, as in a call (P11).
#guard all "test a {\n  type.b() returns c\n}" == [(.P11, 2, 3)]
#guard all "entry fn h(r: R): R {\n  let x: T = let.b()\n  return x\n}" == [(.P11, 2, 14)]

-- What running the test finds: a call with no answer (X4), a second answer to a call
-- (X6), an answer no call uses (U12).
#guard all (users ++ "test known {\n  Users.find(7) returns (name = \"Ada\")\n  handle((id = 8))\n}") ==
  [(.X4, 24, 6)]
#guard all (users ++ "test known {\n  Users.find(7) returns (name = \"Ada\")\n" ++
  "  Users.find(7) returns (name = \"Bo\")\n  handle((id = 7))\n}") == [(.X6, 26, 3)]
#guard all (users ++ "test known {\n  Users.find(7) returns (name = \"Ada\")\n" ++
  "  Users.find(9) returns (name = \"Bo\")\n  handle((id = 7))\n}") == [(.U12, 26, 3)]

-- The layout: `returns` on the answer's line.
#guard formatsAs ("test known {Users.find( 7 )returns(name=\"Ada\") handle((id = 7))}")
  "test known {\n  Users.find(7) returns (name = \"Ada\")\n  handle((id = 7))\n}\n"

-- The record shows the call, not its answer.
#guard (match parseProgram (users ++ answered) with
  | .ok file => IR.runTestsIR (IR.lower "users.bm" file)
  | .error _ => []) ==
  [("known", some ["test known", "  handle((id = 7))", "  Users.find(7)",
    "  returns (status = 200, body = \"Ada\")"])]

end ButtermilkTest.Answers
