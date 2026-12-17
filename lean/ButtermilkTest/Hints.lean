import ButtermilkText
import Buttermilk

/-!
# Inlay hints

The hints in a file, each as its line, column and label (notebook:
reference/editors).
-/

namespace ButtermilkTest.Hints

open Buttermilk ButtermilkText

/-- The hints in a text: line, column and label. Nothing when it cannot be read. -/
def hints (text : String) : List (Nat × Nat × String) :=
  match parseProgram text with
  | .ok file => file.inlayHints.map fun h => (h.position.line, h.position.column, h.label)
  | .error _ => []

-- A list's numbers and texts show their item type after them; a value whose type is
-- written next to it shows none.
def lists := "type Name: string\ntype Names: list<Name>\nlet names: Names = [\"Ada\", \"Bo\"]\nlet a: Name = \"Cy\""
#guard hints lists == [(3, 26, ": Name"), (3, 32, ": Name")]

-- What `return` gives, when written bare, shows the function's result type.
def returns := "platform Process {\n  out type ExitCode: int\n}\n\nentry fn main(): ExitCode {\n  return 0\n}"
#guard hints returns == [(6, 11, ": ExitCode")]

-- A value given to a call shows the parameter's name before it, unless it is
-- written as exactly that name; a part's name labels its value, so no type.
def calls := "type Body: string\ntype R: (body: Body)\n\nfn echo(body: Body): R {\n  return (body = body)\n}\n\nlet b: Body = \"x\"\nlet r: R = echo(b)\nlet body: Body = \"y\"\nlet s: R = echo(body)"
#guard hints calls == [(9, 17, "body:")]

-- A platform's operation names its parameters too, in a function and in a test,
-- and a test's `returns` shows the operation's result type.
def platforms := "type Id: int\ntype Count: int\n\nplatform Users {\n  fn count(of: Id): Count\n}\n\nplatform Process {\n  out type ExitCode: int\n}\n\nentry fn main(): ExitCode needs { Users } {\n  let n: Count = Users.count(7)\n  return 0\n}\n\ntest counted {\n  Users.count(7) returns 1\n  main()\n}"
#guard hints platforms ==
  [(13, 30, "of:"), (14, 11, ": ExitCode"), (18, 15, "of:"), (18, 27, ": Count")]

-- An entry point a test calls names its parameter, and a list given to it shows its
-- item type in each item.
def tests := "type Argument: string\n\nplatform Process {\n  in type Arguments: list<Argument>\n  out type ExitCode: int\n}\n\nentry fn main(arguments: Arguments): ExitCode {\n  return 0\n}\n\ntest build {\n  main([\"build\"])\n}"
#guard hints tests == [(9, 11, ": ExitCode"), (13, 8, "arguments:"), (13, 16, ": Argument")]

-- A type's function names its parameters after the one it is called on.
def methods := "type Money: int\nop Money: +\n\nfn (money: Money) withTip(tip: Money): Money {\n  return money + tip\n}\n\nlet price: Money = 5\nlet total: Money = price.withTip(2)"
#guard hints methods == [(9, 34, "tip:")]

-- A file that cannot be read has none.
#guard hints "let" == []

end ButtermilkTest.Hints
