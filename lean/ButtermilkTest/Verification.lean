import ButtermilkText
import Buttermilk

/-! Function contracts, from the reader through compile-time checking. -/

namespace ButtermilkTest.Verification

open Buttermilk ButtermilkText

def errors (s : String) : List Error :=
  match parseProgram s with
  | .ok f => checkAll f
  | .error e => [e]

def ids (s : String) := (errors s).map (·.id.code)

def stock := "type Stock: int\nop Stock: -\n"
def removal (clauses : String) (body : String := "stock - 1") :=
  stock ++ "fn removeOne(stock: Stock): Stock " ++ clauses ++ " { return " ++ body ++ " }\n"
def both := "requires stock > 0 ensures result >= 0"
def program (clauses : String := both) (arg : String := "5") (body : String := "stock - 1") :=
  removal clauses body ++ "entry fn run(): Stock { return removeOne(" ++ arg ++ ") }"

-- Neither clause needs the other. The comparison is independent of the type's operations.
#guard ids (program both) == []
#guard ids (program "requires stock >= 1") == []
#guard (parseProgram (program "ensures result > -2")).isOk
#guard ids "type Stock: int fn id(result: Stock): Stock ensures result >= -2147483648 { return result } entry fn run(): Stock { return id(0) }" == []

-- Clause names are reserved. Only the postcondition gives result special meaning.
#guard ids "type Stock: int let requires: Stock = 1" == ["P11"]
#guard ids "type Stock: int let ensures: Stock = 1" == ["P11"]
#guard ids (program "requires stock > 0 requires stock > 1") == []
#guard ids (program "ensures result > 0 ensures result > 1") == ["K6", "K6"]
#guard ids (program "ensures result > 0 requires stock > 0") == ["P31"]
#guard ids (program "requires stock < 0") == ["K4"]
#guard ids (program "requires stock > stock") == ["P31"]

-- Only one integer-backed input and output. Subjects and literal bounds are checked.
#guard ids "type N: int entry fn f(n: N): N requires n > 1 { return n }" == ["K1"]
#guard ids "type N: int op N: - fn f(x: N, y: N): N requires x > 0 { return x - y } entry fn run(): N { return f(2, 1) }" == []
#guard ids "type S: string fn f(s: S): S requires s > 1 { return s } entry fn run(): S { return f(\"hi\") }" == ["K1"]
#guard ids (program "requires other > 1") == ["K2"]
#guard ids (program "ensures stock >= 0") == ["K2"]
#guard ids (program "requires stock >= -2147483649") == ["K3"]
#guard ids (program "ensures result > 2147483648") == ["K3"]

-- Formatting keeps the comparison together, including a negative bound.
#guard (format "fn f(x:N):N requires x> -2 ensures result>= -3{return x}").toOption ==
  some "fn f(x: N): N\n  requires x > -2\n  ensures result >= -3\n{\n  return x\n}\n"

-- The check is on the actual argument, even without an enclosing contract.
#guard ids (program both "0") == ["K4"]
#guard ids (program "requires stock >= 5" "5") == []
#guard ids (program "requires stock > 5" "5") == ["K4"]
#guard ids (program both "-1") == ["K4"]
#guard ids (program both "5 - 1") == []
#guard ids (removal both ++ "entry fn sell(stock: Stock): Stock { return removeOne(stock) }") == ["K4"]
#guard ids (removal both ++ "let result: Stock = removeOne(0) entry fn run(): Stock { return result }") == ["K4"]
#guard ids (removal both ++ "entry fn run(): Stock { return removeOne(removeOne(0)) }") == ["K4", "K4"]
#guard ids (removal both ++ "entry fn run(): Stock { let n: Stock = 5 - 2 return removeOne(n) }") == []
#guard ids (removal both ++ "entry fn run(): Stock { let n: Stock = 0 return removeOne(n) }") == ["K4"]
#guard ids (removal both ++ "let a: Stock = b let b: Stock = 5 entry fn run(): Stock { let n: Stock = a return removeOne(n) }") == []
-- A local or a parameter hides the positive global. A global alias uses its own scope.
#guard ids (removal both ++ "let n: Stock = 5 entry fn get(): Stock { return n } entry fn run(n: Stock): Stock { return removeOne(n) }") == ["K4"]
#guard ids (removal both ++ "let a: Stock = b let b: Stock = 0 entry fn run(): Stock { let b: Stock = 8 let c: Stock = removeOne(b) return c - removeOne(a) }") == ["K4"]
#guard ids (removal both ++ "entry fn run(): Stock { return removeOne(1) } test a { let n: Stock = removeOne(0) take(n) } entry fn take(n: Stock): Stock { return n }") == ["K4"]
#guard ids (stock ++ "fn (x: Stock) less(): Stock requires x > 0 { return x - 1 } let n: Stock = 0 entry fn run(): Stock { return n.less() }") == ["K4"]
#guard (errors (program both "0")).map (fun e => (e.position.line, e.position.column)) == [(4, 42)]
#guard (irCommand "stock.bm" (program both "0")).stdout == ""
#guard (irCommand "stock.bm" (program both "0")).exit == 1

-- A good test input cannot hide a counterexample at the lower endpoint.
#guard ids (program both "5" "stock - 2") == ["K5"]
#guard ids (program "requires stock > 0 ensures result > 0") == ["K5"]
#guard ids (program "requires stock >= 2 ensures result > 0") == []
#guard ids (program "requires stock >= 0 ensures result >= -1" "0") == []
#guard ids (program both "1" "stock - 1 - 1") == ["K5"]
#guard ids (program both "1" "stock - -1") == ["K6"]
#guard ids (program both "1" "stock - -1 - 1") == ["K6"]
#guard ids (program "ensures result >= -2147483648") == ["K6"]
#guard ids (program "requires stock > -2147483648 ensures result >= -2147483648") == []
#guard ids "type N: int fn id(x: N): N ensures result >= 0 { return x } entry fn run(): N { return id(5) }" == ["K5"]
#guard ids (program both "5" "one - stock" ++ " let one: Stock = 1") == ["K5"]
#guard ids (stock ++ "fn removeOne(stock: Stock): Stock " ++ both ++
  " { let one: Stock = 1 let n: Stock = stock - one return n } entry fn run(): Stock { return removeOne(5) }") == []
#guard ids (stock ++ "fn removeOne(stock: Stock): Stock " ++ both ++
  " { let n: Stock = stock - -1 return n - 1 } entry fn run(): Stock { return removeOne(5) }") == ["K6"]
-- A call result cannot serve as a postcondition proof in this slice.
#guard ids (removal both ++ "fn sell(x: Stock): Stock ensures result >= 0 { return removeOne(5) - x } entry fn run(): Stock { return sell(0) }") == ["K5"]
#guard (irCommand "stock.bm" (program both "5" "stock - 2")).exit == 1
#guard (irCommand "stock.bm" (program both)).stdout == (irCommand "stock.bm" (program "")).stdout

-- A caller's requirement can establish a callee's requirement.
def sale (clause : String) (arg : String := "5") (body : String := "return removeOne(n)") :=
  removal both ++ "fn sell(n: Stock): Stock " ++ clause ++ " { " ++ body ++
  " } entry fn run(): Stock { return sell(" ++ arg ++ ") }"

#guard ids (sale "requires n > 0") == []
#guard ids (sale "requires n >= 1") == []
#guard ids (sale "requires n >= 2" "2" "let available: Stock = n return removeOne(available)") == []
#guard ids (sale "") == ["K4"]
#guard ids (sale "requires n >= 0") == ["K4"]
#guard ids (sale "requires n > 0" "0") == ["K4"]
#guard ids (sale "requires n > 0" "5" "return removeOne(n - 1)") == ["K4"]

-- Returning the call preserves the callee's guarantee.
#guard ids (sale "requires n > 0 ensures result >= 0") == []
#guard ids (sale "requires n > 0 ensures result > 0") == ["K5"]
#guard ids (sale "requires n >= 0 ensures result >= 0") == ["K4", "K5"]
#guard ids (removal both "stock - 2" ++ "fn sell(n: Stock): Stock requires n > 0 ensures result >= 0 { return removeOne(n) } entry fn run(): Stock { return sell(5) }") == ["K5", "K5"]

#guard ids (removal both ++
  "fn sell(n: Stock): Stock requires n > 0 ensures result >= 0 { return removeOne(n) } " ++
  "fn ship(n: Stock): Stock requires n > 0 ensures result >= 0 { return sell(n) } " ++
  "entry fn run(): Stock { return ship(5) }") == []

#guard ids (sale "requires n >= 2" "2" "let remaining: Stock = n - 1 return removeOne(remaining)") == []
#guard ids (sale "requires n >= 1" "2" "let remaining: Stock = n - 1 return removeOne(remaining)") == ["K4"]
#guard ids (sale "requires n >= 2" "2" "return removeOne(n - -1)") == ["K6"]

open Buttermilk.Verification in
def report (text : String) : List Check :=
  (parseProgram text).toOption.map checks |>.getD []

def twoSales (clause : String) :=
  sale clause "2" "let remaining: Stock = n - 1 return removeOne(remaining)"

-- The call report retains its proof and points to both the argument and the clause.
#guard match report (twoSales "requires n >= 2") with
  | c :: _ =>
    c.kind == .requiresAtCall && c.function == "removeOne" &&
      c.clause.subject.position.line == 3 && c.position.line == 4 &&
      (match c.outcome with | .proved b => b.lo == some 1 && b.hi == some 2147483646 | _ => false)
  | _ => false

#guard match report (twoSales "requires n >= 1") with
  | c :: _ =>
    c.clause.subject.position.line == 3 && c.position.line == 4 &&
      (match c.outcome with | .failed e => e.id.code == "K4" | _ => false)
  | _ => false

-- Forwarding preserves the callee's evidence, even for a weaker caller clause.
#guard (report (sale "requires n > 0 ensures result >= -1")).any fun c =>
  c.kind == .ensures && c.function == "sell" &&
    (match c.outcome with | .proved b => b.lo == some 0 && b.hi.isNone | _ => false)

-- Before the binding the name is absent. Before the return its range is known.
#guard match (parseProgram (twoSales "requires n >= 2")).toOption.map Verification.facts with
  | some points =>
    let snapshots := (points.filter (fun (pos, _) => pos.line == 4)).take 2
    (snapshots.map fun (_, names) => (names.lookup "remaining").map (·.lo)) == [none, some 1]
  | none => false

#guard match parseProgram (program both ++ " entry fn show(n: Stock): Stock { return n }\n" ++
    "test demo { let left: Stock = 5 - 2 show(left) }") with
  | .ok file =>
    let snapshots := (Verification.facts file).filter (fun (pos, _) => pos.line == 5)
    (snapshots.map fun (_, names) => (names.lookup "left").map (·.lo)) == [none, some 3]
  | _ => false

-- Upper bounds include or exclude the endpoint as written.
#guard ids (program "requires stock <= 5" "5") == []
#guard ids (program "requires stock < 5" "5") == ["K4"]
#guard ids (program "requires stock <= 5 ensures result < 5" "5" "stock - 0") == ["K5"]
#guard ids (program "requires stock < 5 ensures result <= 4" "4" "stock - 0") == []

#guard ids (program "requires stock == 5 ensures result == 4") == []
#guard ids (program "requires stock == 5" "4") == ["K4"]
#guard ids (program "requires stock != 5" "5") == ["K4"]
#guard ids (program "requires stock != 5" "4") == []
#guard ids (program "requires stock > 0 ensures result != 0") == ["K5"]
#guard ids (program "requires stock >= 2 ensures result != 0") == []

#guard ids (program "requires stock + 1 == 11 ensures result + 1 == 10" "10") == []
#guard ids (program "requires stock + 1 == 11 ensures result + 1 == 11" "10") == ["K5"]
#guard ids (program "requires stock > 0 ensures result + 1 == stock") == []
#guard ids (program "requires stock > 0 ensures result + 1 == stock" "5" "stock - 2") == ["K5"]

#guard ids (sale "requires n < 5 ensures result <= 4" "4") == ["K4", "K5"]
#guard ids (removal "requires stock <= 10 ensures result <= 10" "stock - 0" ++
  "fn sell(n: Stock): Stock requires n < 10 ensures result <= 10 { return removeOne(n) } " ++
  "entry fn run(): Stock { return sell(4) }") == []
#guard ids (removal "requires stock == 5 ensures result != 0" ++
  "fn sell(n: Stock): Stock requires n == 5 ensures result != 0 { return removeOne(n) } " ++
  "entry fn run(): Stock { return sell(5) }") == []
#guard ids (program "requires stock - 1 >= 0 ensures result + 1 == stock" "1") == []
#guard ids (program "requires stock + 2147483648 > 0") == ["K3"]
#guard (format "fn f(x:N):N requires x< -2 ensures result+1!= -3{return x}").toOption ==
  some "fn f(x: N): N
  requires x < -2
  ensures result + 1 != -3
{
  return x
}
"

def localReturn (body : String) :=
  stock ++ "fn removeOne(stock: Stock): Stock requires stock > 0 ensures result + 1 == stock { " ++
  body ++ " } entry fn run(): Stock { return removeOne(5) }"

#guard ids (localReturn "let remaining: Stock = stock - 1 return remaining") == []
#guard ids (localReturn "let remaining: Stock = stock - 2 return remaining") == ["K5"]
#guard ids (localReturn "let remaining: Stock = stock - 1 let final: Stock = remaining return final") == []
#guard ids (localReturn "let more: Stock = stock - -1 let remaining: Stock = more - 2 return remaining") == ["K6"]

def twoRemovals (minimum : String) (decrement : String := "1") :=
  removal "requires stock > 0 ensures result + 1 == stock" ("stock - " ++ decrement) ++
  "fn sellTwo(stock: Stock): Stock requires stock >= " ++ minimum ++
  " ensures result + 2 == stock { let remaining: Stock = removeOne(stock) return removeOne(remaining) } " ++
  "entry fn run(): Stock { return sellTwo(5) }"

#guard ids (twoRemovals "2") == []
#guard (ids (twoRemovals "1")).contains "K4"
#guard (ids (twoRemovals "2" "2")).contains "K5"

def fourRemovals (minimum : String) (claimedChange : String := "2") :=
  removal "requires stock > 0 ensures result + 1 == stock" ++
  "fn sellTwo(stock: Stock): Stock requires stock >= 2 ensures result + " ++ claimedChange ++
  " == stock { let remaining: Stock = removeOne(stock) return removeOne(remaining) } " ++
  "fn sellFour(stock: Stock): Stock requires stock >= " ++ minimum ++
  " ensures result + 4 == stock { let remaining: Stock = sellTwo(stock) return sellTwo(remaining) } " ++
  "entry fn run(): Stock { return sellFour(5) }"

#guard ids (fourRemovals "4") == []
#guard (ids (fourRemovals "3")).contains "K4"
#guard (ids (fourRemovals "4" "1")).contains "K5"

def tipContract (currency : String) (clause : String := "ensures result.currency == money.currency") :=
  "type Cents: int type Currency: string type Money: (amount: Cents, currency: Currency) op Cents: + " ++
  "fn (money: Money) withTip(tip: Cents): Money " ++ clause ++
  " { return (amount = money.amount + tip, currency = " ++ currency ++ ") } " ++
  "entry fn run(): Currency { let price: Money = (amount = 500, currency = \"EUR\") let tipped: Money = price.withTip(50) return tipped.currency }"

-- Calculating the previous step must leave both policy and repositories intact.
def backContract (policy repos : String) :=
  "type Step: first | last type Path: string type Paths: list<Path> " ++
  "type Policy: (mode: Step, fallback: Step) " ++
  "type Setup: (step: Step, policy: Policy, paths: Paths) " ++
  "fn back(c: Setup): Setup ensures result.policy == c.policy ensures result.paths == c.paths " ++
  "{ let current: Step = c.step let previous: Step = match current { first => first last => first } " ++
  "return (step = previous, policy = " ++ policy ++ ", paths = " ++ repos ++ ") } " ++
  "entry fn run(c: Setup): Setup { let b: Setup = back(c) return (step = b.step, policy = (mode = b.policy.mode, fallback = b.policy.fallback), paths = b.paths) }"

#guard ids (backContract "c.policy" "c.paths") == []
#guard ids (backContract "(mode = first, fallback = last)" "c.paths") == ["K5"]
#guard ids (backContract "c.policy" "[]") == ["K5"]

-- Each branch may construct its own record or keep the original.
def nestedBack (paths : String) :=
  (backContract "c.policy" "c.paths").replace
    ("let previous: Step = match current { first => first last => first } " ++
      "return (step = previous, policy = c.policy, paths = c.paths)")
    ("return match current { first => c last => { let mode: Step = c.policy.mode " ++
      "match mode { first => c last => (step = first, policy = c.policy, paths = " ++ paths ++ ") } } }")

-- Three decisions in a program with only two functions.
#guard ids ((nestedBack "c.paths").replace "return match current"
  "return match current { first => c last => match current" |>.replace
    "} } } } entry" "} } } } } entry") == []

#guard ids (nestedBack "c.paths") == []
#guard ids (nestedBack "[]") == ["K5"]

def conditionalCopy (currency : String) :=
  (tipContract "money.currency").replace "op Cents: +" "op Cents: +, <="
    |>.replace "return (amount = money.amount + tip, currency = money.currency)"
      ("let total: Cents = money.amount + tip return if total <= 0 " ++
        "{ (amount = total, currency = money.currency) } else { (amount = total, currency = " ++ currency ++ ") }")

#guard ids (conditionalCopy "money.currency") == []
#guard ids (conditionalCopy "\"USD\"") == ["K5"]

#guard (errors (nestedBack "[]")).any (·.message.endsWith "on path current = last → mode = last")
#guard (errors (conditionalCopy "\"USD\"")).any (·.message.endsWith "on path else")
#guard ids ((nestedBack "c.paths").replace "first => c last => {" "first => (step = last, policy = c.policy, paths = []) last => {") == ["K5"]

-- An ordinary call must pass the input at the position promised by the helper.
def ordinaryCopy (call : String) :=
  "type Path: string type Paths: list<Path> type Setup: (paths: Paths, prior: Paths) " ++
  "fn choose(fallback: Setup, source: Setup): Setup ensures result.paths == source.paths " ++
  "{ return (paths = source.paths, prior = fallback.prior) } " ++
  "fn back(setup: Setup, other: Setup): Setup ensures result.paths == setup.paths " ++
  "{ " ++ call ++ " } entry fn run(a: Setup, b: Setup): Setup { return back(a, b) }"

def directCopy := ordinaryCopy "return choose(other, setup)"
#guard ids directCopy == []
#guard ids (ordinaryCopy "return choose(setup, other)") == ["K5"]
#guard ids (ordinaryCopy "let saved: Setup = choose(other, setup) return saved") == []
#guard ids (directCopy.replace "ensures result.paths == source.paths" "") == ["K5"]
#guard ids (directCopy.replace "paths = source.paths, prior = fallback.prior"
  "paths = fallback.paths, prior = source.prior") == ["K5", "K5"]
#guard ids (directCopy.replace "result.paths == setup.paths" "result.paths == setup.prior") == ["K5"]

def twiceForwarded := directCopy.replace "entry fn run(a: Setup, b: Setup): Setup { return back(a, b) }"
  ("fn again(a: Setup, b: Setup): Setup ensures result.paths == a.paths " ++
   "{ return back(a, b) } entry fn run(a: Setup, b: Setup): Setup { return again(a, b) }")
#guard ids twiceForwarded == []
#guard ids (twiceForwarded.replace "ensures result.paths == source.paths" "") == ["K5", "K5"]

def branchForward (args : String) :=
  (ordinaryCopy ("let mode: Mode = setup.mode return match mode { keep => setup switchTo => choose(" ++
    args ++ ") }")).replace "type Setup: (" "type Mode: keep | switchTo type Setup: (mode: Mode, "
    |>.replace "return (paths =" "return (mode = fallback.mode, paths ="

#guard ids (branchForward "other, setup") == []
#guard ids (branchForward "setup, other") == ["K5"]

#guard ids (tipContract "money.currency") == []
#guard ids (tipContract "\"USD\"") == ["K5"]
#guard ids (tipContract "money.currency" "ensures result.currency == money.amount") == ["K2"]
#guard ids (tipContract "money.currency" "ensures result.missing == money.currency") == ["K2"]

def bounded := "requires stock >= 1 requires stock <= 10 ensures result >= 0 ensures result <= 9"
#guard ids (program bounded "5") == []
#guard ids (program bounded "0") == ["K4"]
#guard ids (program bounded "11") == ["K4"]
#guard ids (program (bounded ++ " ensures result <= 8") "5") == ["K5"]

#guard ids (removal bounded ++
  "fn sell(n: Stock): Stock requires n >= 1 requires n <= 10 ensures result <= 9 { return removeOne(n) } " ++
  "entry fn run(): Stock { return sell(5) }") == []
#guard ids (removal bounded ++
  "fn sell(n: Stock): Stock requires n >= 1 requires n <= 11 { return removeOne(n) } " ++
  "entry fn run(): Stock { return sell(5) }") == ["K4"]
#guard ids (tipContract "money.currency" "ensures result.currency == money.currency ensures result.currency == money.currency") == []

def amountContract (amount addend : String) :=
  "type Cents: int type Money: (amount: Cents, paidTip: Cents) op Cents: + " ++
  "fn (money: Money) withTip(tip: Cents): Money ensures result.amount == money.amount + " ++ addend ++
  " { return (amount = " ++ amount ++ ", paidTip = tip) } " ++
  "entry fn run(): Money { let price: Money = (amount = 500, paidTip = 50) return price.withTip(price.paidTip) }"

#guard ids (amountContract "money.amount + tip" "tip") == ["K6"]
#guard ids (amountContract "money.amount + 0" "tip") == ["K5"]
#guard ids ("type Cents: int type Money: (amount: Cents) op Cents: + " ++
  "fn (money: Money) unchanged(): Money ensures result.amount == money.amount + 0 " ++
  "{ return (amount = money.amount + 0) } " ++
  "entry fn run(): Money { let price: Money = (amount = 500) return price.unchanged() }") == []

-- A guarantee can compare the result with the input without an offset, and through
-- branches that narrow the input.
def quarter (clauses : String) (top : String := "45") (minutes : String := "int") :=
  "type Minute: " ++ minutes ++ " op Minute: " ++ (if top == "minute - 1" then "-, <= " else "<= ") ++
  "fn quarterStart(minute: Minute): Minute requires minute >= 0 requires minute <= 59 " ++ clauses ++
  " { return if 45 <= minute { " ++ top ++ " } else if 30 <= minute { 30 } else if 15 <= minute { 15 } else { 0 } } " ++
  "entry fn run(): Minute { return quarterStart(37) }"

#guard ids (quarter "ensures result <= minute ensures result + 15 > minute" "45") == []
#guard ids (quarter "ensures result <= minute ensures result + 15 > minute" "45" "long") == []
#guard ids (quarter "ensures result <= minute" "46") == ["K5"]
#guard ids (quarter "ensures result + 14 > minute" "45") == ["K5"]
#guard ids (quarter "ensures result <= minute ensures result + 15 > minute" "minute - 1") == []
#guard ids (quarter "ensures result >= minute" "minute") == ["K5"]
#guard (errors (quarter "ensures result + 14 > minute")).map (·.message) ==
  ["cannot prove `result + 14 > minute` for `quarterStart`: `result - minute` ranges from -14 to 0"]
#guard ids (program "requires stock > 0 ensures result < stock") == []
#guard ids (program "requires stock > 0 ensures result < stock" "5" "stock - 0") == ["K5"]
#guard ids (program "requires stock > 0 ensures result <= stock" "5" "stock - 0") == []
#guard ids (program "requires stock > 0 ensures result < other") == ["K2"]
#guard (format "fn f(x:N):N ensures result<=x{return x}").toOption ==
  some "fn f(x: N): N
  ensures result <= x
{
  return x
}
"

-- A function with any number of parameters can carry clauses. Each requirement names
-- an integer parameter; a guarantee compares the result with a literal or with a
-- parameter of its type. Other parameters are passed along.
def slot (clauses : String) (arg : String := "37") (top : String := "45") :=
  "type Minute: int op Minute: <= type Label: string op Label: == " ++
  "fn slotStart(label: Label, minute: Minute): Minute " ++ clauses ++
  " { return if label == \"hourly\" { 0 } else if 45 <= minute { " ++ top ++
  " } else if 30 <= minute { 30 } else if 15 <= minute { 15 } else { 0 } } " ++
  "entry fn run(label: Label): Minute { return slotStart(label, " ++ arg ++ ") }"

def slotClauses := "requires minute >= 0 requires minute <= 59 ensures result >= 0 ensures result <= minute"
-- #guard ids (slot slotClauses) == []
#guard ids (slot slotClauses "60") == ["K4"]
#guard ids (slot slotClauses "37" "60") == ["K5"]
#guard ids (slot (slotClauses ++ " ensures result + 15 > minute")) == ["K5"]
#guard ids (slot "requires label >= 0") == ["K1"]
#guard ids (slot "requires other >= 0") == ["K2"]
#guard ids (slot "requires minute >= 0 ensures result <= label") == ["K2"]
#guard ids (slot "requires minute >= 0 requires minute <= 2147483648") == ["K3"]
#guard (errors (slot slotClauses "60")).map (·.message) ==
  ["cannot establish `minute <= 59` for `slotStart`: the known range is 60 to 60"]

def twoInts (clauses : String) (args : String := "3, 9") :=
  "type Minute: int op Minute: -, <= " ++
  "fn later(first: Minute, second: Minute): Minute " ++ clauses ++
  " { return if first <= 0 { second - 1 } else { second - 1 } } " ++
  "entry fn run(): Minute { return later(" ++ args ++ ") }"

#guard ids (twoInts "requires first >= 0 requires second >= 1 ensures result + 1 == second ensures result >= 0") == []
#guard ids (twoInts "requires first >= 0 requires second >= 1 ensures result >= 0" "3, 0") == ["K4"]
#guard ids (twoInts "requires first >= 0 requires second >= 1 ensures result + 1 == first") == ["K5"]
#guard ids "type N: int op N: - entry fn f(a: N, b: N): N requires a > 1 { return a - b }" == ["K1"]

-- A relational guarantee covers every arm of a returned match.
def perHour (clauses : String) (fourTop : String := "45") :=
  "type Minute: int op Minute: <= type PushesPerHour: one | two | four " ++
  "fn slotStart(pushesPerHour: PushesPerHour, minute: Minute): Minute " ++ clauses ++
  " { return match pushesPerHour { one => 0 two => if 30 <= minute { 30 } else { 0 } " ++
  "four => if 45 <= minute { " ++ fourTop ++ " } else if 30 <= minute { 30 } else if 15 <= minute { 15 } else { 0 } } } " ++
  "entry fn run(pushesPerHour: PushesPerHour): Minute { return slotStart(pushesPerHour, 37) }"

def perHourClauses := "requires minute >= 0 requires minute <= 59 ensures result <= minute ensures result + 60 > minute"
#guard ids (perHour perHourClauses) == []
#guard ids (perHour perHourClauses "46") == ["K5"]
#guard ids (perHour (perHourClauses ++ " ensures result + 30 > minute")) == ["K5"]
#guard (errors (perHour perHourClauses "46")).map (·.message) ==
  ["cannot prove `result <= minute` for `slotStart`: `result - minute` ranges from -59 to 1"]

def boundedTip (amount tip : String)
    (upper : String := " requires money.amount + tip <= 2147483647") :=
  "type Cents: int type Money: (amount: Cents) op Cents: + " ++
  "let price: Money = (amount = " ++ amount ++ ") " ++
  "fn (money: Money) withTip(tip: Cents): Money " ++
  "requires money.amount + tip >= -2147483648" ++ upper ++
  " ensures result.amount == money.amount + tip " ++
  "{ return (amount = money.amount + tip) } " ++
  "entry fn run(): Money { return price.withTip(" ++ tip ++ ") }"

#guard ids (boundedTip "500" "50") == []
#guard ids (boundedTip "2147483647" "1") == ["K4"]
#guard ids (boundedTip "-2147483648" "-1") == ["K4"]
#guard ids (boundedTip "500" "50" "") == ["K6"]
#guard ids (boundedTip "500" "50" " requires money.amount + tip <= 2147483648") == ["K6"]
#guard (errors (boundedTip "2147483647" "1")).any
  (fun e => e.id.code == "K4" && (e.message.splitOn "money.amount + tip <= 2147483647").length == 2)

def localTip (amount tip : String) (before : String := "") :=
  ((boundedTip "500" tip).replace "let price: Money = (amount = 500) " "").replace
    "return price.withTip" (before ++ "let price: Money = (amount = " ++ amount ++ ") return price.withTip")

#guard ids (localTip "500" "50") == []
#guard ids (localTip "2147483647" "1") == ["K4"]
#guard (errors (localTip "2147483647" "1")).any
  (fun e => e.id.code == "K4" && (e.message.splitOn "2147483648 to 2147483648").length == 2)
#guard ids (localTip "amount" "50" "let amount: Cents = 500 ") == []
#guard ids (((boundedTip "500" "50").replace "return price.withTip"
  "let price: Money = (amount = 2147483647) return price.withTip") ++
  "entry fn useGlobal(): Money { return price.withTip(0) }") == ["K4"]

def twoTips (amount first second : String) :=
  (localTip amount first).replace ("return price.withTip(" ++ first ++ ")")
    ("let tipped: Money = price.withTip(" ++ first ++ ") return tipped.withTip(" ++ second ++ ")")

#guard ids (twoTips "500" "50" "10") == []
#guard ids (twoTips "2147483646" "1" "1") == ["K4"]
#guard ids (twoTips "-2147483647" "-1" "-1") == ["K4"]
#guard (errors (twoTips "2147483646" "1" "1")).map (·.message) ==
  ["cannot establish `money.amount + tip <= 2147483647` for `Money.withTip`: the known range is 2147483648 to 2147483648"]

def nonnegativeTips (program : String) :=
  program.replace "requires money.amount + tip >=" "requires tip >= 0 requires money.amount + tip >="

#guard ids (nonnegativeTips (localTip "500" "50")) == []
#guard ids (nonnegativeTips (localTip "500" "-1")) == ["K4"]
#guard (errors (nonnegativeTips (localTip "500" "-1"))).map (·.message) ==
  ["cannot establish `tip >= 0` for `Money.withTip`: the known range is -1 to -1"]
#guard (errors (nonnegativeTips (localTip "2147483647" "1"))).map (·.message) ==
  ["cannot establish `money.amount + tip <= 2147483647` for `Money.withTip`: the known range is 2147483648 to 2147483648"]
#guard ids (nonnegativeTips (twoTips "500" "50" "10")) == []
#guard (errors (nonnegativeTips (twoTips "500" "50" "-1"))).map (·.message) ==
  ["cannot establish `tip >= 0` for `Money.withTip`: the known range is -1 to -1"]
#guard ids ((nonnegativeTips (localTip "500" "50")).replace "requires tip >=" "requires money >=") == ["K1"]

def inferTipLowerBound (program : String) :=
  (nonnegativeTips program).replace " requires money.amount + tip >= -2147483648" ""

#guard ids (inferTipLowerBound (localTip "500" "50")) == []
#guard ids (inferTipLowerBound (localTip "-2147483648" "0")) == []
#guard ids (inferTipLowerBound (twoTips "500" "50" "10")) == []
#guard (errors (inferTipLowerBound (localTip "500" "-1"))).map (·.message) ==
  ["cannot establish `tip >= 0` for `Money.withTip`: the known range is -1 to -1"]
#guard (errors (inferTipLowerBound (localTip "2147483647" "1"))).map (·.message) ==
  ["cannot establish `money.amount + tip <= 2147483647` for `Money.withTip`: the known range is 2147483648 to 2147483648"]
#guard ids ((inferTipLowerBound (localTip "500" "50")).replace "tip >= 0" "tip >= -1") == ["K6"]

def forwardedTip (bound : String) (body : String := "return invoice.withTip(service)") :=
  ((inferTipLowerBound (localTip "500" "50")).replace
    "entry fn run(): Money" ("fn (invoice: Money) addServiceTip(service: Cents): Money" ++
      " requires service >= 0 " ++ bound ++ " { " ++ body ++ " } entry fn run(): Money")).replace
    "return price.withTip(50)" "return price.addServiceTip(50)"

#guard ids (forwardedTip "requires invoice.amount + service <= 2147483647") == []
#guard ids (forwardedTip "requires invoice.amount + service <= 1000") == []
#guard ids (forwardedTip "requires invoice.amount + service <= 2147483648") == ["K4"]
#guard ids (forwardedTip "") == ["K4"]
#guard (errors (forwardedTip "")).any
  (fun e => (e.message.splitOn "money.amount + tip <= 2147483647").length == 2)
#guard ids (forwardedTip "requires invoice.amount + service >= -2147483648") == ["K4"]
#guard ids (forwardedTip "requires invoice.amount + service <= 2147483647"
  "return invoice.withTip(service + 0)") == ["K4"]

def forwardingGuarantee (addend : String) :=
  (forwardedTip "requires invoice.amount + service <= 2147483647").replace
    " { return invoice.withTip(service)"
    (" ensures result.amount == invoice.amount + " ++ addend ++ " { return invoice.withTip(service)")

#guard ids (forwardingGuarantee "service") == []
#guard ids (forwardingGuarantee "0") == ["K5"]
#guard ids ((forwardingGuarantee "service").replace " ensures result.amount == money.amount + tip" "") == ["K5"]
#guard ids ((forwardingGuarantee "service").replace "return price.addServiceTip(50)"
  "let tipped: Money = price.addServiceTip(50) return tipped.withTip(10)") == []

def forwardingCurrency (calleeClause wrapperClause : String) :=
  forwardingGuarantee "service"
    |>.replace "type Money: (amount: Cents)"
      "type Currency: string type Money: (amount: Cents, currency: Currency, alternate: Currency)"
    |>.replace "amount = 500)" "amount = 500, currency = \"EUR\", alternate = \"USD\")"
    |>.replace "amount = money.amount + tip)"
      "amount = money.amount + tip, currency = money.currency, alternate = money.alternate)"
    |>.replace "ensures result.amount == money.amount + tip"
      ("ensures result.amount == money.amount + tip " ++ calleeClause)
    |>.replace "ensures result.amount == invoice.amount + service"
      ("ensures result.amount == invoice.amount + service " ++ wrapperClause)

#guard ids (forwardingCurrency "ensures result.currency == money.currency"
  "ensures result.currency == invoice.currency") == []
#guard ids (forwardingCurrency "" "ensures result.currency == invoice.currency") == ["K5"]
#guard ids (forwardingCurrency "ensures result.currency == money.currency"
  "ensures result.currency == invoice.alternate") == ["K5"]
#guard ids ((forwardingCurrency "ensures result.currency == money.currency"
  "ensures result.currency == invoice.currency").replace
  "currency = money.currency, alternate = money.alternate"
  "currency = money.alternate, alternate = money.currency") == ["K5", "K5"]

def returnBoundTip (program : String) :=
  program.replace "return invoice.withTip(service)"
    "let tipped: Money = invoice.withTip(service) return tipped"

#guard ids (returnBoundTip (forwardingGuarantee "service")) == []
#guard ids (returnBoundTip (forwardingGuarantee "0")) == ["K5"]
#guard ids (returnBoundTip (forwardingCurrency "ensures result.currency == money.currency"
  "ensures result.currency == invoice.currency")) == []
#guard ids (returnBoundTip (forwardingCurrency "" "ensures result.currency == invoice.currency")) == ["K5"]
#guard ids (returnBoundTip ((forwardingGuarantee "service").replace "return price.addServiceTip(50)"
  "let tipped: Money = price.addServiceTip(50) return tipped.withTip(10)")) == []

def checkoutGuarantees (program : String) :=
  program
    |>.replace "entry fn run(): Money"
      ("fn (invoice: Money) checkout(tip: Cents): Money requires tip >= 0 " ++
        "requires invoice.amount + tip <= 2147483647 " ++
        "ensures result.amount == invoice.amount + tip ensures result.currency == invoice.currency " ++
        "{ return invoice.addServiceTip(tip) } entry fn run(): Money")
    |>.replace "return price.addServiceTip(50)" "return price.checkout(50)"

def checkoutProgram (middleCurrency : String) :=
  checkoutGuarantees (returnBoundTip (forwardingCurrency
    "ensures result.currency == money.currency" middleCurrency))

#guard ids (checkoutProgram "ensures result.currency == invoice.currency") == []
#guard (errors (checkoutProgram "")).map (·.message) ==
  ["cannot prove `result.currency == invoice.currency` for `Money.checkout`"]
#guard (errors ((checkoutProgram "ensures result.currency == invoice.currency").replace
  " ensures result.amount == invoice.amount + service" "")).map (·.message) ==
  ["cannot prove `result.amount == invoice.amount + tip` for `Money.checkout`"]

def conditionalCheckout (yes no : String) :=
  (checkoutProgram "ensures result.currency == invoice.currency" ++
    " entry fn runMiddle(): Money { let price: Money = (amount = 500, currency = \"EUR\", alternate = \"USD\") return price.addServiceTip(50) }")
    |>.replace "op Cents: +" "op Cents: +, <="
    |>.replace "ensures result.amount == invoice.amount + tip ensures result.currency"
      "ensures result.currency"
    |>.replace "return invoice.addServiceTip(tip)"
      ("return if tip <= 0 { " ++ yes ++ " } else { " ++ no ++ " }")

def changedCurrency := "(amount = invoice.amount, currency = invoice.alternate, alternate = invoice.currency)"

#guard ids (conditionalCheckout "invoice" "invoice.addServiceTip(tip)") == []
#guard ids (conditionalCheckout changedCurrency "invoice.addServiceTip(tip)") == ["K5"]
#guard ids (conditionalCheckout "invoice" changedCurrency) == ["K5"]
#guard (errors (conditionalCheckout "invoice" changedCurrency)).map (·.message) ==
  ["cannot prove `result.currency == invoice.currency` for `Money.checkout` on path else"]

def conditionalAmountCheckout (program : String) :=
  program.replace "requires invoice.amount + tip <= 2147483647 ensures result.currency"
    "requires invoice.amount + tip <= 2147483647 ensures result.amount == invoice.amount + tip ensures result.currency"

#guard ids (conditionalAmountCheckout
  (conditionalCheckout "invoice" "invoice.addServiceTip(tip)")) == []
#guard (errors ((conditionalAmountCheckout
  (conditionalCheckout "invoice" "invoice.addServiceTip(tip)")).replace "if tip <= 0" "if tip <= 1")).map (·.message) ==
  ["cannot prove `result.amount == invoice.amount + tip` for `Money.checkout`"]
#guard ids (conditionalAmountCheckout (conditionalCheckout "invoice" "invoice")) == ["K5"]

def checkoutThenTip (amount first second : String) :=
  conditionalAmountCheckout (conditionalCheckout "invoice" "invoice.addServiceTip(tip)")
    |>.replace "return price.checkout(50)"
      ("let checked: Money = price.checkout(" ++ first ++ ") return checked.withTip(" ++ second ++ ")")
    |>.replace "entry fn run(): Money { let price: Money = (amount = 500"
      ("entry fn run(): Money { let price: Money = (amount = " ++ amount)

#guard ids (checkoutThenTip "500" "50" "10") == []
#guard ids (checkoutThenTip "500" "0" "10") == []
#guard (errors (checkoutThenTip "2147483646" "1" "1")).map (·.message) ==
  ["cannot establish `money.amount + tip <= 2147483647` for `Money.withTip`: the known range is 2147483648 to 2147483648"]

end ButtermilkTest.Verification
