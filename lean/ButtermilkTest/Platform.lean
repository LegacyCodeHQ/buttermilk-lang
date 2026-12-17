import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Platform types

`platform in|out|in out type` (notebook: reference/platform-types): what reads,
B1, B2, which parts are unused, the layout and the IR.
-/

namespace ButtermilkTest.Platform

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

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def base := "type Status: int\ntype Body: string\n"
def echo := "entry fn echo(request: Request): Response {\n  return (status = 200, body = request.body)\n}\n"

-- An entry point takes what comes in and makes what goes out.
#guard all (base ++ "platform in type Request: (body: Body)\nplatform out type Response: (status: Status, body: Body)\n" ++
  echo) == []
-- `in out`: Buttermilk makes one, and reads it.
#guard all (base ++ "platform in out type Response: (status: Status, body: Body)\n" ++
  "platform in type Request: (body: Body)\n" ++ echo) == []

-- B1: a platform type has parts.
#guard errors (base ++ "platform out type Code: int") == [(.B1, 3, 19)]
#guard errors (base ++ "platform out type Reply: ok | missing") == [(.B1, 3, 19)]
-- B2: Buttermilk does not make a value of an `in` type.
#guard errors (base ++ "platform in type Request: (body: Body)\nlet r: Request = (body = \"x\")") ==
  [(.B2, 4, 18)]
-- T4: a platform type's name is a type's. B1 is about a platform declaration only,
-- so a plain type of the same name is not one.
#guard errors (base ++ "type Request: int\nplatform in type Request: (body: Body)") == [(.T4, 4, 18)]

-- B2 and the IR follow the type a name finds, the first declared with it: a plain
-- type of the platform type's name is no platform type.
#guard errors (base ++ "type Request: (body: Body)\nplatform in type Request: (body: Body)\n" ++
  "let r: Request = (body = \"x\")") == [(.T4, 4, 18)]
#guard (match parse (base ++ "type Request: (body: Body)\nplatform in type Request: (body: Body)") with
  | .ok file => (IR.lower "e.bm" file).types.map (·.platform) == [none, none, none, none, none]
  | .error _ => false)

#guard (match parse (base ++ "platform in type Request: (body: Body)\nlet r: Request = (body = \"x\")") with
  | .ok file => ((check file).find? (·.id == .B2)).map (fun e => (e.message, e.fix))
  | .error _ => none) ==
  some ("`Request` comes from the framework, so Buttermilk can't make one",
    "make it in a `test`, or receive it as an entry point's parameter: `entry fn handle(request: Request)`")

-- U3 for a part of an `in` type that nothing reads; an `out` type's parts are read by
-- its framework.
#guard all (base ++ "platform in type Request: (body: Body, path: Body)\n" ++
  "platform out type Response: (status: Status, body: Body)\n" ++ echo) == [.U3]

-- Reading errors.
#guard errors "platform type X: int" == [(.P26, 1, 10)]
#guard errors "platform in X: int" == [(.P26, 1, 13)]
#guard errors "let in: Body = \"x\"" == [(.P11, 1, 5)]

-- The layout: one line, one space between the keywords.
#guard formatsAs (base ++ "platform   in   out type  Session:(user:Body)")
  (base ++ "\nplatform in out type Session: (user: Body)\n")

-- The IR says which types are the platform's, and which way they go.
#guard (match parse (base ++ "platform in type Request: (body: Body)\nplatform out type Response: (status: Status, body: Body)\n" ++ echo) with
  | .ok file => (IR.lower "e.bm" file).types.map (·.platform) == [none, none, some "in", some "out", none]
  | .error _ => false)

end ButtermilkTest.Platform
