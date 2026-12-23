import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Platform types

`platform Http { in type … }` (notebook: reference/platforms): what reads,
B2, which parts are unused, the layout and the IR.
-/

namespace ButtermilkTest.Platform

open Buttermilk ButtermilkText

/-- The checker's errors, each an ID, a line and column; or the reading error. -/
def errors (text : String) : List (ErrorId × Nat × Nat) :=
  match parseProgram (withProcess text) with
  | .ok file => (ruleErrors file).map fun e => (e.id, e.position.line, e.position.column)
  | .error e => [(e.id, e.position.line, e.position.column)]

/-- Every error's ID, unused ones included. -/
def all (text : String) : List ErrorId :=
  match parseProgram (withProcess text) with
  | .ok file => (check file).map (·.id)
  | .error e => [e.id]

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def base := "type Status: int\ntype Body: string\n"
def echo := "entry fn echo(request: Request): Response {\n  return (status = 200, body = request.body)\n}\n"

def http := "platform Http {\n  in type Request: (body: Body)\n  out type Response: (status: Status, body: Body)\n}\n"

-- An entry point takes what comes in and makes what goes out.
#guard all (base ++ http ++ echo) == []
-- `in out`: Buttermilk makes one, and reads it.
#guard all (base ++ "platform Http {\n  in out type Response: (status: Status, body: Body)\n" ++
  "  in type Request: (body: Body)\n}\n" ++ echo) == []
-- A platform with types and operations; one with operations only.
#guard all ("type Body: string\nplatform Store {\n  out type Record: (body: Body)\n  fn save(record: Record): unit\n}\n" ++
  "entry fn main(): ExitCode needs { Store } {\n  Store.save(r)\n  return 0\n}\n" ++
  "let r: Record = (body = \"x\")") == []

-- Platform declarations accept choices in every direction.
#guard errors (base ++ "platform Http {\n  out type Code: int\n}") == []
#guard errors (base ++ "platform Http {\n  out type Reply: ok | missing\n}") == []
#guard errors (base ++ "platform Http {\n  in type Reply: ok | missing\n}") == []
#guard errors (base ++ "platform Http {\n  in out type Reply: ok | missing\n}") == []

private def replyBody := "type Body: string\nop Body: ==\n"
private def replyChoice := "type Reply: missing | found(body: Body)\n"
private def makeReply :=
  "entry fn reply(body: Body): Reply {\n  return if body == \"\" { missing } else { found(body = body) }\n}\n"
private def outputReply := replyBody ++ "platform Http { out " ++ replyChoice ++ "}\n" ++ makeReply

-- The caller of an entry point reads the fields of its result, whether or not a platform declares the type.
#guard all outputReply == []
#guard all (replyBody ++ replyChoice ++ makeReply) == []
-- A field that stays inside the program must be read, unless a platform's `out` type declares it.
private def innerReply := (makeReply.replace "entry fn" "fn") ++
  "entry fn known(body: Body): Known {\n  let made: Reply = reply(body)\n  return match made { missing => no found => yes }\n}\ntype Known: yes | no\n"
#guard all (replyBody ++ replyChoice ++ innerReply) == [.U3]
#guard all (replyBody ++ "platform Http { out " ++ replyChoice ++ "}\n" ++ innerReply) == []
#guard all (outputReply.replace "{ missing }" "{ found(body = body) }") == [.U2]

#guard (match parseProgram outputReply with
  | .ok file =>
    (IR.lowerSource "reply.bm" file).types.any fun t =>
      t.name == "Reply" && t.platform == some "out" &&
        (match t.body with | .choices cs => cs.length == 2 | _ => false)
  | .error _ => false)

private def incomingReply : String :=
  "type Body: string\nplatform Http { in type Reply: missing | found(body: Body) }\n" ++
  "entry fn showReply(reply: Reply): Body { return match reply { missing => \"\" found => reply.body } }\n"

#guard (checkCommand "reply.bm" incomingReply).exit == 0
#guard all (incomingReply.replace "found => reply.body" "found => \"\"") == [.U3]
#guard all (incomingReply.replace "missing => \"\" " "") == [.MA2]
#guard all (incomingReply.replace "missing | found(body: Body)" "missing(body: Body) | found(body: Body)") == [.U3]
#guard all (incomingReply.replace "in type Reply" "in out type Reply" |>.replace "found => reply.body" "found => \"\"") == []
-- The declaration itself supplies tags even when this entry only constructs one.
#guard all ("type Body: string\nplatform Http { in out type Reply: missing | found(body: Body) }\n" ++
  "entry fn makeReply(body: Body): Reply { return found(body = body) }\n") == []
#guard all (incomingReply ++ "entry fn rejectBare(): Reply { return missing }\n") == [.B2]
#guard all (incomingReply ++ "entry fn rejectPayload(): Reply { return found(body = \"hello\") }\n") == [.B2]
#guard (checkCommand "reply.bm"
  (incomingReply ++ "test handlesBoth { let reply: Reply = found(body = \"hello\") showReply(reply) }\n" ++
    "test handlesMissing { showReply(missing) }\n")).exit == 0

-- B2: Buttermilk does not make a value of an `in` type.
#guard errors (base ++ http ++ "let r: Request = (body = \"x\")") == [(.B2, 7, 18)]
-- T4: a platform type's name is a type's.
#guard errors (base ++ "type Request: int\nplatform Http {\n  in type Request: (body: Body)\n}") ==
  [(.T4, 5, 11)]
-- C6: a platform declares something. C1: its name is no type's.
#guard errors "platform Http {\n}" == [(.C6, 1, 10)]
#guard errors (base ++ "platform Body {\n  fn print(value: any): unit\n}") |>.any (·.1 == .C1)

-- B2 and the IR follow the type a name finds, the first declared with it: a plain
-- type of the platform type's name is no platform type.
#guard (match parseProgram (base ++ "type Request: (body: Body)\nplatform Http {\n  in type Request: (body: Body)\n}") with
  | .ok file => (IR.lower "e.bm" file).types.map (·.platform) == [none, none, none, none]
  | .error _ => false)

#guard (match parseProgram (base ++ http ++ "let r: Request = (body = \"x\")") with
  | .ok file => ((check file).find? (·.id == .B2)).map (fun e => (e.message, e.fix))
  | .error _ => none) ==
  some ("`Request` comes from the framework, so Buttermilk can't make one",
    "make it in a `test`, or receive it as an entry point's parameter: `entry fn handle(request: Request)`")

-- U3 for a part of an `in` type that nothing reads; an `out` type's parts are read by
-- its framework. U8 is for a platform with operations that nothing needs.
#guard all (base ++ "platform Http {\n  in type Request: (body: Body, path: Body)\n" ++
  "  out type Response: (status: Status, body: Body)\n}\n" ++ echo) == [.U3]
#guard all (base ++ http ++ echo ++ "platform Console {\n  fn print(value: any): unit\n}") == [.U8, .U9]

-- M4: a platform with only types has nothing to call, so nothing needs it.
#guard errors (base ++ http ++ "entry fn handle(request: Request): Response needs { Http } {\n" ++
  "  return (status = 200, body = request.body)\n}") == [(.M4, 7, 53), (.M7, 7, 53)]

-- Reading errors.
#guard errors "platform Http {\n  type X: (a: X)\n}" == [(.P26, 2, 3)]
#guard errors "platform Http {\n  in X: int\n}" == [(.P26, 2, 6)]
#guard errors "platform Http {\n  let x: X = 1\n}" == [(.P23, 2, 3)]
#guard errors "contract Console {\n}" == [(.P1, 1, 1)]
#guard errors "let in: Body = \"x\"" == [(.P11, 1, 5)]

-- The layout: each item on its own line, one space between the keywords.
#guard formatsAs (base ++ "platform Http{   in   out type  Session:(user:Body) fn ping(): unit}")
  (base ++ "\nplatform Http {\n  in out type Session: (user: Body)\n\n  fn ping(): unit\n}\n")

-- The IR says which types are the platform's, and which way they go.
#guard (match parseProgram (base ++ http ++ echo) with
  | .ok file => (IR.lower "e.bm" file).types.map (·.platform) == [none, none, some "in", some "out"]
  | .error _ => false)

end ButtermilkTest.Platform
