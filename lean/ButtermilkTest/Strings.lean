import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# Strings

`string`, text literals and their escapes (notebook: primitives/strings): what reads,
what fits, P24 and P25, the layout, and how the reference writes text.
-/

namespace ButtermilkTest.Strings

open Buttermilk ButtermilkText

/-- The checker's errors, each an ID, a line and column; or the reading error. -/
def errors (text : String) : List (ErrorId × Nat × Nat) :=
  match parseProgram text with
  | .ok file => (ruleErrors file).map fun e => (e.id, e.position.line, e.position.column)
  | .error e => [(e.id, e.position.line, e.position.column)]

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

/-- What a value is, written as the reference writes it. -/
def shows (text : String) : Option String :=
  match parseProgram text with
  | .ok file => (file.values.head?.bind fun v => evalValue file evalFuel [] v.value v.type.text).map
      Result.show
  | .error _ => none

def body := "type Body: string\n"

-- A text literal fits a type stored as `string`, with any Unicode character.
#guard errors (body ++ "let a: Body = \"hello, wörld ☕\"") == []
-- The escapes: a quote, a backslash, a line break, a tab.
#guard errors (body ++ "let a: Body = \"say \\\"hi\\\" \\\\ \\n \\t\"") == []
#guard shows (body ++ "let a: Body = \"say \\\"hi\\\"\\t\\\\\"") == some "\"say \\\"hi\\\"\\t\\\\\""
-- An empty literal.
#guard errors (body ++ "let a: Body = \"\"") == []

-- P24: a `\` that starts no escape.
#guard errors (body ++ "let a: Body = \"c:\\q\"") == [(.P24, 2, 15)]
-- P25: no closing quote on the line, even when one follows on a later line.
#guard errors (body ++ "let a: Body = \"open\nlet b: Body = \"x\"") == [(.P25, 2, 15)]
#guard errors (body ++ "let a: Body = \"open\\\"") == [(.P25, 2, 15)]

-- V5: text fits only `string`, a number only `int`.
def meters := "type Meters: int\n"
#guard errors (meters ++ "let m: Meters = \"3\"") == [(.V5, 2, 17)]
#guard errors (body ++ "let b: Body = 3") == [(.V5, 2, 15)]
-- O2: a `string` type has no operations.
#guard errors (body ++ "op Body: +") == [(.O2, 2, 10)]
-- T2: `string` is a primitive, so a value of it goes through a declared type.
#guard errors "let a: string = \"x\"" == [(.T2, 1, 8)]
#guard errors "type Box: (inside: string)" == [(.T2, 1, 20)]

-- A literal is one token, spaces and punctuation inside it included.
#guard formatsAs (body ++ "let a:Body=\"x , (y) = z\"") (body ++ "\nlet a: Body = \"x , (y) = z\"\n")

end ButtermilkTest.Strings
