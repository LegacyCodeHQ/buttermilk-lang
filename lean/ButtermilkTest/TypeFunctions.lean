import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# A type's functions

`fn (money: Money) doubled(): Money` and `price.doubled()` (notebook:
reference/functions#a-type-s-functions): what reads, what the checker accepts,
F8–F12, the unused rules, the layout, and what running a test records.
-/

namespace ButtermilkTest.TypeFunctions

open Buttermilk ButtermilkText

/-- Every error's ID and where, those running tests finds included. -/
def all (text : String) : List (ErrorId × Nat × Nat) :=
  match parseProgram text with
  | .ok file => (checkAll file).map fun e => (e.id, e.position.line, e.position.column)
  | .error e => [(e.id, e.position.line, e.position.column)]

/-- Every error's ID. -/
def ids (text : String) : List ErrorId := (all text).map (·.1)

/-- What running a valid file's tests records. -/
def records (text : String) : Option (List String) :=
  match parseProgram text with
  | .ok file =>
    if (checkAll file).isEmpty then
      some ((IR.runTestsIR (IR.lower "" file)).flatMap fun (_, r) => r.getD ["does not run"])
    else none
  | .error _ => none

/-- The text formats to exactly this. -/
def formatsAs (text formatted : String) : Bool :=
  match format text with
  | .ok out => out == formatted
  | .error _ => false

def money := "type Cents: int\nop Cents: +\ntype Currency: string\n" ++
  "type Money: (amount: Cents, currency: Currency)\n" ++
  "op Money: + (a, b) = (amount = a.amount + b.amount, currency = a.currency)\n" ++
  "fn (money: Money) doubled(): Money {\n  return money + money\n}\n" ++
  "fn (money: Money) withTip(tip: Cents): Money {\n" ++
  "  return (amount = money.amount + tip, currency = money.currency)\n}\n" ++
  "let price: Money = (amount = 500, currency = \"EUR\")\n"

/-- An entry point using `price` through `use`, and a test of it. -/
def paying (use : String) := money ++ s!"entry fn pay(): Money \{\n  return {use}\n}\n" ++
  "test pays {\n  pay()\n}\n"

-- Accepted: a type's functions, called with a dot, one after another, and run.
#guard all (paying "price.doubled().withTip(50)") == []
#guard records (paying "price.doubled().withTip(50)") ==
  some ["test pays", "  pay()", "  returns (amount = 1050, currency = \"EUR\")"]
-- On a part, on a call, and inside a sum (`withTip` is unused there: U10).
#guard ids (money ++ "type Order: (price: Money)\nlet order: Order = (price = price)\n" ++
  "entry fn pay(): Money {\n  return order.price.doubled()\n}\ntest pays {\n  pay()\n}\n") == [.U10]
#guard ids (paying "price.doubled() + price") == [.U10]
-- Two types may each have a function of one name.
#guard ids (money ++ "fn (cents: Cents) doubled(): Cents {\n  return cents + cents\n}\n" ++
  "entry fn pay(): Cents {\n  return price.doubled().amount.doubled()\n}\ntest pays {\n  pay()\n}\n") |>.all
  (· != .F7)

-- F8: a type's function belongs to the program's own type, not a platform's.
#guard ids ("type Body: string\nplatform Http {\n  in type Request: (body: Body)\n}\n" ++
  "fn (request: Request) body2(): Body {\n  return request.body\n}\n") |>.contains .F8
-- F9: it is no entry point.
#guard ids (money ++ "entry fn (money: Money) pay(): Money {\n  return money\n}\n") |>.contains .F9
-- F10: it does not share a name with a part.
#guard ids (money ++ "fn (money: Money) amount(): Cents {\n  return money.amount\n}\n") |>.contains .F10
-- F11: a call with a dot names a function of the value's type.
#guard (all (paying "price.tripled()")).any (·.1 == .F11)
-- F12: the value it is called on has a type: an undeclared name has none.
#guard (all (paying "cost.doubled()")).any (·.1 == .F12)
-- A plain call does not reach a type's function.
#guard (all (paying "doubled(price)")).any (·.1 == .F5)
-- F7: one type's function, twice.
#guard ids (money ++ "fn (money: Money) doubled(): Money {\n  return money\n}\n") |>.contains .F7
-- Pure: no `needs` (F4), as any function that is no entry point.
#guard ids ("platform Console {\n  fn print(value: any): unit\n}\n" ++ money ++
  "fn (money: Money) shown(): Money needs { Console } {\n  Console.print(money)\n  return money\n}\n")
  |>.contains .F4
-- U10: a type's function nothing calls.
#guard (all (money ++ "entry fn pay(): Money {\n  return price\n}\n")).any
  fun e => e.1 == .U10 && e.2.1 == 6
-- O8: no type's function calls itself.
#guard ids (money ++ "fn (money: Money) loop(): Money {\n  return money.loop()\n}\n") |>.contains .O8

-- The layout: `fn (money: Money) doubled()`, and calls with no space around `.`.
#guard formatsAs "fn(money:Money)doubled():Money{return money . doubled ( )}"
  "fn (money: Money) doubled(): Money {\n  return money.doubled()\n}\n"

-- In an editor, a type's function is its own name, `doubled`, where it is declared
-- and where it is called.
#guard (match parseProgram (paying "price.doubled().withTip(50)") with
  | .ok file => (file.relatedNames ⟨14, 17⟩).map fun n => (n.position.line, n.position.column, n.text)
  | .error _ => []) == [(6, 19, "doubled"), (14, 16, "doubled")]

end ButtermilkTest.TypeFunctions
