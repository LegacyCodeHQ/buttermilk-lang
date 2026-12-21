import ButtermilkText
import Buttermilk
import ButtermilkTest.Verification
import ButtermilkTest.Format

/-! A clause on a record's number field compared with a literal (notebook:
reference/verification, "A field's range"). -/

namespace ButtermilkTest.FieldRanges

open Buttermilk ButtermilkText
open ButtermilkTest.Format (formatsAs)

def square := "type Meters: int\nop Meters: +\ntype Square: (side: Meters)\n"

/-- Each clause of the first function as (subject, field, comparison, literal, offsets). -/
def clauses (src : String) : List (String × Option String × String × Nat) :=
  match parseProgram src with
  | .ok f => match f.fns.head? with
    | some m => (m.pre ++ m.post).map fun c =>
        (c.subject.text, c.field.map (·.text), c.literal, c.offsets.length)
    | none => []
  | .error _ => []

-- A requirement on a parameter's field, and a guarantee on a result's field.
#guard clauses (square ++ "fn grown(square: Square): Square requires square.side >= 0 " ++
  "ensures result.side >= 1 { return (side = square.side + 1) }") ==
  [("square", some "side", "0", 0), ("result", some "side", "1", 0)]

-- Literal arithmetic on the left, and a negative literal.
#guard clauses (square ++ "fn grown(square: Square): Square requires square.side - 1 < 100 " ++
  "ensures result.side + 1 <= -5 { return square }") ==
  [("square", some "side", "100", 1), ("result", some "side", "-5", 1)]

-- The existing field forms read as before: no field range.
#guard clauses ("type Cents: int\nop Cents: +\ntype Money: (amount: Cents)\n" ++
  "fn (money: Money) withTip(tip: Cents): Money requires money.amount + tip <= 2147483647 " ++
  "ensures result.amount == money.amount + tip { return (amount = money.amount + tip) }") ==
  [("money", none, "2147483647", 0), ("result", none, "", 0)]

-- The formatter keeps each clause on its own line.
#guard formatsAs (square ++ "fn grown(square: Square): Square requires square.side>=0 ensures result.side>=1 " ++
  "{ return (side = square.side + 1) }")
  ("type Meters: int\nop Meters: +\n\ntype Square: (side: Meters)\n\nfn grown(square: Square): Square\n  requires square.side >= 0\n  ensures result.side >= 1\n{\n  return (side = square.side + 1)\n}\n")

-- Checking and proving (K1–K5).
open ButtermilkTest.Verification (ids errors)

def grown (guarantee : String := "ensures result.side >= 1 ") :=
  square ++ "fn grown(square: Square): Square requires square.side >= 0 requires square.side <= 100 " ++
  guarantee ++ "{ return (side = square.side + 1) } "

def perimeter (pre : String := "requires square.side >= 0 requires square.side <= 100 ") :=
  "fn (square: Square) perimeter(): Meters " ++ pre ++ "ensures result >= 0 " ++
  "{ return square.side + square.side + square.side + square.side } "

-- A record literal, a name bound to one, and a parameter passed on prove the requirement.
#guard ids (grown ++ "let small: Square = (side = 5) " ++
  "entry fn build(): Square { let a: Square = grown((side = 5)) return grown(small) }") == ["U6"]
#guard ids (grown ++ "let small: Square = (side = 5) " ++
  "entry fn build(): Square { return grown(small) }") == []
#guard ids (grown ++ "fn regrown(square: Square): Square requires square.side >= 5 requires square.side <= 50 " ++
  "{ return grown(square) } entry fn build(): Square { return regrown((side = 7)) }") == []

-- An argument outside the requirement, or unknown, fails at the call.
#guard ids (grown ++ "entry fn build(): Square { return grown((side = 101)) }") == ["K4"]
#guard (errors (grown ++ "entry fn build(): Square { return grown((side = 101)) }")).map (·.message) ==
  ["cannot establish `square.side <= 100` for `grown`: the known range is 101 to 101"]
#guard ids (grown ++ "entry fn build(outside: Square): Square { return grown(outside) }") == ["K4", "K4"]

-- The body must establish a field of the result.
#guard ids (grown "ensures result.side >= 2 " ++ "entry fn build(): Square { return grown((side = 5)) }") == ["K5"]
#guard (errors (grown "ensures result.side >= 2 " ++ "entry fn build(): Square { return grown((side = 5)) }")).map
  (·.message) == ["cannot prove `result.side >= 2` for `grown`: the known range is 1 to 101"]

-- A record in and a number out: the field's requirements bound the body.
#guard ids (square ++ perimeter ++ "let unit: Square = (side = 1) " ++
  "entry fn build(): Meters { return unit.perimeter() }") == []
#guard ids (square ++ perimeter "" ++ "let unit: Square = (side = 1) " ++
  "entry fn build(): Meters { return unit.perimeter() }") == ["K5"]

-- A local made by a call knows the field ranges the callee's body gives every
-- input it accepts, when the call's arguments meet its requirements.
#guard ids (grown ++ "entry fn build(): Square { let a: Square = grown((side = 5)) return grown(a) }") == ["K4"]
#guard (errors (grown ++ "entry fn build(): Square { let a: Square = grown((side = 5)) return grown(a) }")).map
  (·.message) == ["cannot establish `square.side <= 100` for `grown`: the known range is 1 to 101"]
#guard ids (square ++ "fn grown(square: Square): Square requires square.side >= 0 requires square.side <= 99 " ++
  "ensures result.side >= 1 { return (side = square.side + 1) } " ++ perimeter ++
  "entry fn build(): Meters { let a: Square = grown((side = 5)) return a.perimeter() }") == []
#guard ids (square ++ "fn grown(square: Square): Square requires square.side >= 0 requires square.side <= 99 " ++
  "ensures result.side >= 1 { return (side = square.side + 1) } " ++ perimeter ++
  "entry fn build(): Meters { let a: Square = grown((side = 100)) return a.perimeter() }") == ["K4", "K4", "K4"]

def growthMethod (maximum amount : String) :=
  square ++ "fn (square: Square) grow(): Square requires square.side >= 0 requires square.side <= " ++
  maximum ++ " ensures result.side >= 1 { return (side = square.side + 1) } " ++ perimeter ++
  "entry fn build(): Meters { let small: Square = (side = " ++ amount ++
  ") let bigger: Square = small.grow() return bigger.perimeter() }"

#guard ids (growthMethod "99" "5") == []
#guard (errors (growthMethod "100" "5")).map (·.message) ==
  ["cannot establish `square.side <= 100` for `Square.perimeter`: the known range is 1 to 101"]
#guard (errors (growthMethod "99" "100")).any (fun e =>
  (e.message.splitOn "for `Square.grow`: the known range is 100 to 100").length == 2)
#guard ids ((growthMethod "99" "5").replace "grow(): Square"
  "grow(increment: Meters): Square requires increment >= 1 requires increment <= 1" |>.replace
  "square.side + 1" "square.side + increment" |>.replace "small.grow()" "small.grow(1)") == []

-- A record from a platform, read in its type's range, has each ranged field in
-- that field type's range, as the boundary checks it.
def order (range : String) (pre : String := "requires square.side >= 0 ") :=
  "type Meters: int" ++ range ++ "\ntype Square: (side: Meters)\n" ++
  "platform Shapes { in type Order: (square: Square) } " ++
  "fn sideOf(square: Square): Meters " ++ pre ++ "ensures result >= 0 { return square.side } " ++
  "entry fn handle(order: Order): Meters { return sideOf(order.square) }"

#guard ids (order " in 0..<1000") == []
#guard ids (order " in 0..<1000" "requires square.side >= 5 ") == ["K4"]
#guard (errors (order " in 0..<1000" "requires square.side >= 5 ")).map (·.message) ==
  ["cannot establish `square.side >= 5` for `sideOf`: the known range is 0 to 999"]
#guard ids (order " in -1..<1000") == ["K4"]
#guard ids (order "") == ["K4"]

-- Only an integer field of a parameter, or of the result, can be named; never in an entry point.
#guard (ids ("type Name: string\ntype User: (name: Name)\n" ++
  "fn named(user: User): User requires user.name >= 0 { return user } " ++
  "entry fn build(): User { return named((name = \"Ada\")) }")).head? == some "K2"
#guard (ids (square ++ "fn grown(square: Square): Square requires square.depth >= 0 { return square } " ++
  "entry fn build(): Square { return grown((side = 1)) }")).head? == some "K2"
#guard (ids (square ++ "fn grown(square: Square): Square requires square.side >= 0 ensures result >= 0 { return square } " ++
  "entry fn build(): Square { return grown((side = 1)) }")).head? == some "K1"
#guard (ids (square ++ "entry fn build(square: Square): Square requires square.side >= 0 { return square }")).head? == some "K1"
#guard (ids (square ++ "fn grown(square: Square): Square requires square.side >= 3000000000 { return square } " ++
  "entry fn build(): Square { return grown((side = 1)) }")).head? == some "K3"

def atLeastOne (side : String) :=
  "type Meters: int op Meters: <= type Square: (side: Meters) " ++
  "fn (square: Square) atLeastOne(): Square ensures result.side >= 1 { " ++
  "return if square.side <= 0 { (side = " ++ side ++ ") } else { square } } " ++
  "entry fn run(square: Square): Meters { let result: Square = square.atLeastOne() return result.side }"

#guard ids (atLeastOne "1") == []
#guard (errors (atLeastOne "0")).map (·.message) ==
  ["cannot prove `result.side >= 1` for `Square.atLeastOne`: a return path admits a value outside the guarantee"]

def acceptAdjusted (minimum : String) :=
  (atLeastOne "1").replace "entry fn run"
    ("fn (square: Square) acceptPositive(): Square requires square.side >= " ++ minimum ++
      " { return square } entry fn run")
    |>.replace "return result.side"
      "let accepted: Square = result.acceptPositive() return accepted.side"

#guard ids (acceptAdjusted "1") == []
#guard (errors (acceptAdjusted "2")).map (·.message) ==
  ["cannot establish `square.side >= 2` for `Square.acceptPositive`: the known lower bound is 1"]
#guard ids ((acceptAdjusted "1").replace "requires square.side >= 1" "requires square.side <= 100") == ["K4"]

def acceptSaved (minimum : String) :=
  (acceptAdjusted minimum).replace "let accepted: Square = result.acceptPositive()"
    "let saved: Square = result let accepted: Square = saved.acceptPositive()"

#guard ids (acceptSaved "1") == []
#guard (errors (acceptSaved "2")).map (·.message) ==
  ["cannot establish `square.side >= 2` for `Square.acceptPositive`: the known lower bound is 1"]
#guard ids ((acceptSaved "1").replace "requires square.side >= 1" "requires square.side <= 100") == ["K4"]
#guard ids ((growthMethod "99" "5").replace "return bigger.perimeter()"
  "let saved: Square = bigger return saved.perimeter()") == []

def prepareAdjusted (minimum : String) :=
  (atLeastOne "1").replace "entry fn run"
    ("fn (square: Square) prepare(): Square ensures result.side >= " ++ minimum ++
      " { let adjusted: Square = square.atLeastOne() return adjusted } entry fn run")
    |>.replace "let result: Square = square.atLeastOne()" "let result: Square = square.prepare()"

#guard ids (prepareAdjusted "1") == []
#guard ids (prepareAdjusted "2") == ["K5"]

def acceptPrepared (minimum : String) :=
  (prepareAdjusted "1").replace "entry fn run"
    ("fn (square: Square) acceptPositive(): Meters requires square.side >= " ++ minimum ++
      " { return square.side } entry fn run")
    |>.replace "return result.side" "return result.acceptPositive()"

#guard ids (acceptPrepared "1") == []
#guard (errors (acceptPrepared "2")).map (·.message) ==
  ["cannot establish `square.side >= 2` for `Square.acceptPositive`: the known lower bound is 1"]
#guard ids ((acceptPrepared "1").replace "ensures result.side >= 1 { let adjusted"
  "ensures result.side >= 2 { let adjusted") == ["K4", "K5"]

#guard ids ((acceptPrepared "1").replace "ensures result.side >= 1 { let adjusted"
  "{ let adjusted") == ["K4"]
#guard ids ((acceptPrepared "1").replace "prepare(): Square ensures"
  "prepare(): Square requires square.side >= 1 ensures") == ["K4", "K4"]

def acceptPreparedDirectly (minimum : String) :=
  (acceptPrepared minimum).replace "fn (square: Square) acceptPositive()"
    "fn acceptPositive(square: Square)"
    |>.replace "let result: Square = square.prepare() return result.acceptPositive()"
      "return acceptPositive(square.prepare())"

#guard ids (acceptPreparedDirectly "1") == []
#guard (errors (acceptPreparedDirectly "2")).map (·.message) ==
  ["cannot establish `square.side >= 2` for `acceptPositive`: the known lower bound is 1"]
#guard ids ((acceptPreparedDirectly "1").replace "prepare(): Square ensures"
  "prepare(): Square requires square.side >= 1 ensures") == ["K4", "K4"]

def returnPreparedDirectly (minimum : String) :=
  (acceptPreparedDirectly "1").replace "entry fn run"
    ("fn (square: Square) ready(): Square ensures result.side >= " ++ minimum ++
      " { return square.prepare() } entry fn run")
    |>.replace "acceptPositive(square.prepare())" "acceptPositive(square.ready())"

#guard ids (returnPreparedDirectly "1") == []
#guard ids (returnPreparedDirectly "2") == ["K4", "K5"]

def returnBuiltLocal (minimum : String) :=
  "type Meters: int type Square: (side: Meters) " ++
  "fn build(side: Meters): Square requires side >= 1 ensures result.side >= " ++ minimum ++
    " { let adjusted: Square = (side = side) return adjusted } " ++
    "entry fn run(): Meters { let built: Square = build(1) return built.side }"

#guard ids (returnBuiltLocal "1") == []
#guard ids (returnBuiltLocal "2") == ["K5"]

def acceptOrdinaryPrepared (minimum : String) :=
  (acceptPreparedDirectly minimum).replace "fn (square: Square) prepare()" "fn prepare(square: Square)"
    |>.replace "square.prepare()" "prepare(square)"

#guard ids (acceptOrdinaryPrepared "1") == []
#guard ids (acceptOrdinaryPrepared "2") == ["K4"]

def acceptPreparedWithArgument (minimum : String) :=
  (acceptPreparedDirectly minimum).replace "type Meters: int" "type Meters: int op Meters: +"
    |>.replace "prepare(): Square ensures" "prepare(extra: Meters): Square requires extra >= 1 ensures"
    |>.replace "let adjusted: Square = square.atLeastOne()"
      "let input: Square = (side = square.side + extra) let adjusted: Square = input.atLeastOne()"
    |>.replace "square.prepare()" "square.prepare(1)"

#guard ids (acceptPreparedWithArgument "1") == []
#guard ids (acceptPreparedWithArgument "2") == ["K4"]
#guard ids ((acceptPreparedWithArgument "1").replace "square.prepare(1)" "square.prepare(0)") ==
  ["K4", "K4"]

def acceptPreparedRanged (minimum : String) :=
  (acceptPrepared minimum).replace "type Meters: int" "type Meters: int in 0..<100"

#guard ids (acceptPreparedRanged "1") == []
#guard ids (acceptPreparedRanged "2") == ["K4"]
#guard ids ((acceptPreparedRanged "1").replace "requires square.side >= 1"
  "requires square.side <= 99") == []

def branchSquare (condition : String) (minimum : String) :=
  "type Meters: int op Meters: <= type Square: (side: Meters) " ++
  "fn build(side: Meters): Square ensures result.side >= " ++ minimum ++
  " { return " ++ condition ++ " } " ++
  "entry fn run(side: Meters): Meters { let built: Square = build(side) return built.side }"

def twoSquares := "if side <= 0 { (side = 1) } else { let larger: Square = (side = 2) larger }"

#guard ids (branchSquare twoSquares "1") == []
#guard ids (branchSquare twoSquares "2") == ["K5"]

def matchedSquares (minimum : String) :=
  "type Mode: small | large type Meters: int type Square: (side: Meters) " ++
  "fn build(mode: Mode): Square ensures result.side >= " ++ minimum ++
  " { return match mode { small => (side = 1) large => (side = 2) } } " ++
  "entry fn run(mode: Mode): Meters { let built: Square = build(mode) return built.side }"

#guard ids (matchedSquares "1") == []
#guard ids (matchedSquares "2") == ["K5"]

def preserveRangedField (minimum : String) :=
  "type Meters: int type Square: (side: Meters) " ++
  "fn keep(square: Square): Square requires square.side >= 1 ensures result.side == square.side " ++
  "ensures result.side >= " ++ minimum ++ " { return square } " ++
  "entry fn run(): Meters { let kept: Square = keep((side = 1)) return kept.side }"

#guard ids (preserveRangedField "1") == []
#guard ids (preserveRangedField "2") == ["K5"]

def mixedSumAndRange (amount : String) :=
  "type Cents: int op Cents: + type Money: (amount: Cents) " ++
  "fn (money: Money) withTip(tip: Cents): Money requires money.amount >= 0 " ++
  "requires money.amount + tip >= -2147483648 requires money.amount + tip <= 2147483647 " ++
  "ensures result.amount == money.amount + tip { return (amount = money.amount + tip) } " ++
  "entry fn run(): Cents { let base: Money = (amount = " ++ amount ++
  ") let tipped: Money = base.withTip(1) return tipped.amount }"

#guard ids (mixedSumAndRange "1") == []
#guard ids (mixedSumAndRange "-1") == ["K4"]
#guard ids (mixedSumAndRange "2147483647") == ["K4"]

def readPreparedField (minimum : String) :=
  (prepareAdjusted "1").replace "entry fn run"
    ("fn measure(square: Square): Meters ensures result >= " ++ minimum ++
      " { let prepared: Square = square.prepare() return prepared.side } entry fn run")
    |>.replace "let result: Square = square.prepare() return result.side" "return measure(square)"

#guard ids (readPreparedField "1") == []
#guard ids (readPreparedField "2") == ["K5"]

def acceptPreparedAfterCheckedReceiver (minimum : String) :=
  (acceptPrepared minimum).replace "prepare(): Square ensures"
    "prepare(): Square requires square.side >= 1 ensures"
    |>.replace "let result: Square = square.prepare()"
      "let base: Square = square.atLeastOne() let result: Square = base.prepare()"

#guard ids (acceptPreparedAfterCheckedReceiver "1") == []
#guard ids (acceptPreparedAfterCheckedReceiver "2") == ["K4"]

def nestedRequirement (argument : String) (range : String := "") :=
  "type Count: int" ++ range ++ " type Stock: (count: Count) type Order: (stock: Stock) " ++
  "fn accept(order: Order): Count requires order.stock.count >= 1 { return order.stock.count } " ++
  "entry fn run(): Count { return accept((stock = (count = " ++ argument ++ "))) }"

#guard ids (nestedRequirement "1") == []
#guard ids (nestedRequirement "0") == ["K4"]
#guard ids ((nestedRequirement "1" " in 1..<10").replace
  "run(): Count { return accept((stock = (count = 1))) }"
  "run(order: Order): Count { return accept(order) }") == []

def textFieldRequirement (name : String) :=
  "type Name: string type User: (name: Name) " ++
  "fn accept(user: User): Name requires user.name == \"Ada\" { return user.name } " ++
  "entry fn run(): Name { return accept((name = \"" ++ name ++ "\")) }"

#guard ids (textFieldRequirement "Ada") == []
#guard ids (textFieldRequirement "Grace") == ["K4"]
#guard ids ((textFieldRequirement "Grace").replace "== \"Ada\"" "!= \"Ada\"") == []

def choiceFieldRequirement (currency : String) :=
  "type Currency: eur | usd type Money: (currency: Currency) " ++
  "fn accept(money: Money): Currency requires money.currency == eur { return money.currency } " ++
  "entry fn run(): Currency { return accept((currency = " ++ currency ++ ")) } " ++
  "entry fn other(): Currency { return " ++ (if currency == "eur" then "usd" else "eur") ++ " }"

#guard ids (choiceFieldRequirement "eur") == []
#guard ids (choiceFieldRequirement "usd") == ["K4"]

def acceptPreparedAfterIdentity (minimum : String) :=
  (acceptPreparedAfterCheckedReceiver minimum).replace
    "let adjusted: Square = square.atLeastOne() return adjusted" "return square"

#guard ids (acceptPreparedAfterIdentity "1") == []
#guard ids (acceptPreparedAfterIdentity "2") == ["K4"]

def localTextFieldRequirement (name : String) :=
  (textFieldRequirement name).replace ("return accept((name = \"" ++ name ++ "\"))")
    ("let user: User = (name = \"" ++ name ++ "\") let saved: User = user return accept(saved)")

#guard ids (localTextFieldRequirement "Ada") == []
#guard ids (localTextFieldRequirement "Grace") == ["K4"]

def localChoiceFieldRequirement :=
  (choiceFieldRequirement "eur").replace "return accept((currency = eur))"
    "let money: Money = (currency = eur) return accept(money)"

#guard ids localChoiceFieldRequirement == []

def checkedNestedRead (minimum : String) :=
  "type Count: int type Stock: (count: Count) type Order: (stock: Stock) " ++
  "fn accept(order: Order): Count requires order.stock.count >= 1 ensures result >= " ++ minimum ++
  " { return order.stock.count } entry fn run(): Count { return accept((stock = (count = 1))) }"

#guard ids (checkedNestedRead "1") == []
#guard ids (checkedNestedRead "2") == ["K5"]

def forwardNestedRequirement (minimum : String) :=
  (checkedNestedRead "1").replace "entry fn run"
    ("fn forward(order: Order): Count requires order.stock.count >= " ++ minimum ++
      " { return accept(order) } entry fn run")
    |>.replace "return accept((stock = (count = 1)))" "return forward((stock = (count = 1)))"

#guard ids (forwardNestedRequirement "1") == []
#guard ids (forwardNestedRequirement "0") == ["K4"]

def choicePayloadRequirement (code : String) :=
  "type Code: int type Status: ready | failed(code: Code) type Job: (status: Status) " ++
  "fn accept(job: Job): Status requires job.status == failed(code = 3) { return job.status } " ++
  "entry fn run(): Code { let job: Job = (status = failed(code = " ++ code ++
    ")) let status: Status = accept(job) return match status { ready => 0 failed => status.code } } " ++
  "entry fn other(): Status { return ready }"

#guard ids (choicePayloadRequirement "3") == []
#guard ids (choicePayloadRequirement "4") == ["K4"]
#guard ids ((choicePayloadRequirement "4").replace "== failed" "!= failed") == []

def acceptPreparedAfterDependentCall (minimum : String) :=
  (acceptPreparedAfterCheckedReceiver minimum).replace "type Meters: int" "type Meters: int in 0..<100"
    |>.replace "let adjusted: Square = square.atLeastOne() return adjusted"
      "return (side = square.side)"

#guard ids (acceptPreparedAfterDependentCall "1") == []
#guard ids (acceptPreparedAfterDependentCall "2") == ["K4"]

def acceptPreparedWithPlainInt (minimum : String) :=
  (acceptPreparedAfterDependentCall minimum).replace "type Meters: int in 0..<100" "type Meters: int"

#guard ids (acceptPreparedWithPlainInt "1") == []
#guard (errors (acceptPreparedWithPlainInt "2")).map (·.message) ==
  ["cannot establish `square.side >= 2` for `Square.acceptPositive`: the known lower bound is 1"]
#guard ids ((acceptPreparedWithPlainInt "1").replace "prepare(): Square requires square.side >= 1"
  "prepare(): Square requires square.side >= 2") == ["K4"]

def acceptPreparedAfterAddingZero (minimum : String) :=
  (acceptPreparedWithPlainInt minimum).replace "type Meters: int" "type Meters: int op Meters: +"
    |>.replace "return (side = square.side)" "return (side = square.side + 0)"

#guard ids (acceptPreparedAfterAddingZero "1") == []
#guard (errors (acceptPreparedAfterAddingZero "2")).map (·.message) ==
  ["cannot establish `square.side >= 2` for `Square.acceptPositive`: the known lower bound is 1"]
#guard ids ((acceptPreparedAfterAddingZero "1").replace "prepare(): Square requires square.side >= 1"
  "prepare(): Square requires square.side >= 2") == ["K4"]

def acceptPreparedAfterSubtractingOne (minimum : String) :=
  (acceptPreparedAfterAddingZero minimum).replace "op Meters: +" "op Meters: -"
    |>.replace "ensures result.side >= 1 { return (side = square.side + 0) }"
      "ensures result.side >= 0 { return (side = square.side - 1) }"

#guard ids (acceptPreparedAfterSubtractingOne "0") == []
#guard (errors (acceptPreparedAfterSubtractingOne "1")).map (·.message) ==
  ["cannot establish `square.side >= 1` for `Square.acceptPositive`: the known lower bound is 0"]

def capSquare (replacement limit required : String) :=
  "type Meters: int op Meters: <= type Square: (side: Meters) " ++
  "fn (square: Square) cap(): Square ensures result.side <= " ++ limit ++
  " { return if square.side <= 99 { square } else { (side = " ++ replacement ++ ") } } " ++
  "fn accept(square: Square): Meters requires square.side <= " ++ required ++
  " { return square.side } entry fn run(square: Square): Meters { return accept(square.cap()) }"

#guard ids (capSquare "99" "99" "99") == []
#guard ids (capSquare "99" "98" "99") == ["K4", "K5"]
#guard ids (capSquare "100" "99" "99") == ["K4", "K5"]
#guard ids (capSquare "100" "100" "100") == []
#guard ids (capSquare "99" "99" "98") == ["K4"]
#guard ids ((capSquare "99" "99" "99").replace
  "requires square.side <= 99" "requires square.side >= 0") == ["K4"]

#guard ids ((capSquare "99" "99" "99")
  |>.replace "Meters: <=" "Meters: <"
  |>.replace "square.side <= 99 {" "square.side < 100 {") == []

#guard ids ((capSquare "99" "99" "99").replace
  "cap(): Square ensures" "cap(): Square requires square.side >= 1 ensures result.side >= 1 ensures"
  |>.replace "entry fn run(square: Square): Meters { return accept(square.cap()) }"
  "entry fn run(): Meters { let square: Square = (side = 1) return accept(square.cap()) }") == []

#guard (errors (capSquare "99" "99" "98")).map (·.message) ==
  ["cannot establish `square.side <= 98` for `accept`: the known upper bound is 99"]

def growCapped (limit : String) :=
  (capSquare "99" "99" limit).replace "op Meters: <=" "op Meters: <= op Meters: +"
    |>.replace "fn accept" ("fn (square: Square) grow(): Square requires square.side <= 99 " ++
      "ensures result.side <= 100 { return (side = square.side + 1) } fn accept")
    |>.replace "return accept(square.cap())"
      "let capped: Square = square.cap() let grown: Square = capped.grow() return accept(grown)"

#guard ids (growCapped "100") == []
#guard ids (growCapped "99") == ["K4"]

def shiftedProjection :=
  "type Meters: int op Meters: - op Meters: <= type Square: (side: Meters) " ++
  "fn (square: Square) atLeastOne(): Square ensures result.side >= 1 " ++
  "{ return if square.side <= 0 { (side = 1) } else { square } } " ++
  "fn measure(square: Square): Meters ensures result >= 0 " ++
  "{ let adjusted: Square = square.atLeastOne() return adjusted.side - 1 } " ++
  "entry fn run(square: Square): Meters { return measure(square) }"

#guard ids shiftedProjection == []
#guard ids (shiftedProjection.replace "ensures result >= 0" "ensures result >= 1") == ["K5"]

def directShiftChain :=
  (acceptPreparedAfterSubtractingOne "0").replace
    "let base: Square = square.atLeastOne() let result: Square = base.prepare()"
    "let result: Square = square.atLeastOne().prepare()"

#guard ids directShiftChain == []
#guard ids (directShiftChain.replace "acceptPositive(): Meters requires square.side >= 0"
  "acceptPositive(): Meters requires square.side >= 1") == ["K4"]

def longShiftChain :=
  (directShiftChain.replace "Meters: int" "Meters: long").replace
    "let result: Square = square.atLeastOne().prepare()"
    "let base: Square = square.atLeastOne() let result: Square = base.prepare()"

#guard ids longShiftChain == []
#guard ids (directShiftChain.replace "Meters: int" "Meters: long") == []
#guard ids (longShiftChain.replace "acceptPositive(): Meters requires square.side >= 0"
  "acceptPositive(): Meters requires square.side >= 1") == ["K4"]
#guard ids (longShiftChain.replace "prepare(): Square requires square.side >= 1"
  "prepare(): Square requires square.side >= 2") == ["K4"]

def longShiftAtMinimum (lower : String) :=
  longShiftChain.replace "square.side <= 0 { (side = 1) }"
    ("square.side < " ++ lower ++ " { (side = " ++ lower ++ ") }")
  |>.replace "Meters: <=" "Meters: <"
  |>.replace "side >= 1" ("side >= " ++ lower)
  |>.replace "side >= 0" "side >= -9223372036854775808"

#guard ids (longShiftAtMinimum "-9223372036854775807") == []
#guard ids (longShiftAtMinimum "-9223372036854775808") == ["K4", "K6"]

def growCappedLong (limit : String) :=
  (growCapped limit).replace "Meters: int" "Meters: long"

#guard ids (growCappedLong "100") == []
#guard ids (growCappedLong "99") == ["K4"]
#guard ids ((growCappedLong "100").replace
  "let capped: Square = square.cap() let grown: Square = capped.grow()"
  "let grown: Square = square.cap().grow()") == []

def growAtMaximum (upper : String) :=
  (growCappedLong "9223372036854775807").replace "99" upper
    |>.replace "ensures result.side <= 100" "ensures result.side <= 9223372036854775807"

#guard ids (growAtMaximum "9223372036854775806") == []
#guard ids (growAtMaximum "9223372036854775807") == ["K4", "K6"]

def scalarLong (helper : String) (cap : String) (comparison : String) (limit : String) (shift : String) :=
  helper.replace "type Square" ("op Meters: " ++ (shift.splitOn " ").head! ++ " type Square") ++
  " fn measure(square: Square): Meters ensures result " ++ comparison ++ " " ++ limit ++
  " { let adjusted: Square = square." ++ cap ++ "() return adjusted.side " ++ shift ++ " } " ++
  "entry fn run(square: Square): Meters { return measure(square) }"

def upperLong (upper : String) :=
  "type Meters: long op Meters: <= type Square: (side: Meters) " ++
  "fn (square: Square) cap(): Square ensures result.side <= " ++ upper ++
  " { return if square.side <= " ++ upper ++ " { square } else { (side = " ++ upper ++ ") } }"

def lowerLong (lower : String) :=
  "type Meters: long op Meters: < type Square: (side: Meters) " ++
  "fn (square: Square) floor(): Square ensures result.side >= " ++ lower ++
  " { return if square.side < " ++ lower ++ " { (side = " ++ lower ++ ") } else { square } }"

#guard ids (scalarLong (upperLong "99") "cap" "<=" "100" "+ 1") == []
#guard ids (scalarLong (upperLong "99") "cap" "<=" "100" "- -1") == []
#guard ids (scalarLong (upperLong "99") "cap" "<=" "99" "+ 1") == ["K5"]
#guard ids (scalarLong (lowerLong "1") "floor" ">=" "0" "- 1") == []
#guard ids (scalarLong (lowerLong "1") "floor" ">=" "0" "+ -1") == []
#guard ids (scalarLong (lowerLong "1") "floor" ">=" "1" "- 1") == ["K5"]
#guard ids (scalarLong (upperLong "9223372036854775806") "cap" "<=" "9223372036854775807" "+ 1") == []
#guard ids (scalarLong (upperLong "9223372036854775807") "cap" "<=" "9223372036854775807" "+ 1") == ["K5"]
#guard ids (scalarLong (lowerLong "-9223372036854775807") "floor" ">=" "-9223372036854775808" "- 1") == []
#guard ids (scalarLong (lowerLong "-9223372036854775808") "floor" ">=" "-9223372036854775808" "- 1") == ["K5"]

def growTwice :=
  (growCappedLong "101").replace "fn accept"
    ("fn (square: Square) growAgain(): Square requires square.side <= 100 " ++
    "ensures result.side <= 101 { return (side = square.side + 1) } fn accept")
  |>.replace "let capped: Square = square.cap() let grown: Square = capped.grow()"
    "let grown: Square = square.cap().grow().growAgain()"

#guard ids growTwice == []
#guard ids (growTwice.replace "let grown: Square = square.cap().grow().growAgain() return accept(grown)"
  "return accept(square.cap().grow().growAgain())") == []
#guard ids (growTwice.replace "fn accept(square: Square): Meters requires square.side <= 101"
  "fn accept(square: Square): Meters requires square.side <= 100") == ["K4"]

def chainedScalar :=
  growTwice.replace
    "fn accept(square: Square): Meters requires square.side <= 101 { return square.side } entry fn run(square: Square): Meters { let grown: Square = square.cap().grow().growAgain() return accept(grown) }"
    ("fn measure(square: Square): Meters ensures result <= 102 " ++
     "{ let grown: Square = square.cap().grow().growAgain() return grown.side + 1 } " ++
     "entry fn run(square: Square): Meters { return measure(square) }")

#guard ids chainedScalar == []
#guard ids (chainedScalar.replace "ensures result <= 102" "ensures result <= 101") == ["K5"]

def guardedLongField (operator limit arithmetic : String) (swapped : Bool := false)
    (requirement : String := "") :=
  "type Side: long op Side: + op Side: - op Side: " ++ operator ++
  " type Square: (side: Side) fn restore(square: Square): Side " ++ requirement ++
  " ensures result >= -9223372036854775808 ensures result <= 9223372036854775807 { return if " ++
  (if swapped then limit ++ " " ++ operator ++ " square.side" else "square.side " ++ operator ++ " " ++ limit) ++
  " { " ++ arithmetic ++ " } else { square.side } } " ++
  "entry fn run(side: Side): Side { let square: Square = (side = side) return restore(square) }"

#guard ids (guardedLongField "<" "9223372036854775807" "square.side + 1 - 1") == []
#guard ids (guardedLongField "<=" "9223372036854775807" "square.side + 1 - 1") == ["K6", "K6"]
#guard ids (guardedLongField ">" "-9223372036854775808" "square.side - 1 + 1") == []
#guard ids (guardedLongField ">=" "-9223372036854775808" "square.side - 1 + 1") == ["K6", "K6"]
#guard ids (guardedLongField ">" "9223372036854775807" "square.side + 1 - 1" true) == []
#guard ids (guardedLongField "<" "9223372036854775807" "square.side + 1 - 1" false
  "requires square.side >= -9223372036854775808") == []
#guard ids ((guardedLongField ">=" "9223372036854775807" "square.side + 1 - 1")
  |>.replace "{ square.side + 1 - 1 } else { square.side }"
    "{ square.side } else { square.side + 1 - 1 }") == []
#guard ids ((guardedLongField "<" "9223372036854775807" "square.other + 1 - 1")
  |>.replace "type Square: (side: Side)" "type Square: (side: Side, other: Side)"
  |>.replace "(side = side)" "(side = side, other = side)") == ["K6", "K6"]
#guard ids ((guardedLongField "<" "9223372036854775807" "square.side + 1 - 1")
  |>.replace "type Square: (side: Side)" "type Size: (side: Side) type Square: (size: Size)"
  |>.replace "square.side" "square.size.side"
  |>.replace "(side = side)" "(size = (side = side))") == []

def guardedGrow (guard branch : String) (method : Bool := false) (op : String := "<") :=
  "type Side: long op Side: " ++ op ++ " op Side: + type Square: (side: Side) " ++
  (if method then "fn (square: Square) grow(): Side " else "fn grow(square: Square): Side ") ++
  "requires square.side < 9223372036854775807 { return square.side + 1 } " ++
  "entry fn run(square: Square): Side { return if " ++ guard ++ branch ++ " }"

#guard ids (guardedGrow "square.side < 9223372036854775807" " { grow(square) } else { square.side }") == []
#guard ids (guardedGrow "square.side <= 9223372036854775807" " { grow(square) } else { square.side }" false "<=") == ["K4"]
#guard ids (guardedGrow "9223372036854775807 > square.side" " { grow(square) } else { square.side }" false ">") == []
#guard ids (guardedGrow "square.side >= 9223372036854775807" " { square.side } else { grow(square) }" false ">=") == []
#guard ids (guardedGrow "square.side < 9223372036854775807" " { square.grow() } else { square.side }" true) == []

def nestedGuards :=
  (guardedGrow "square.side < 9223372036854775807"
    " { if square.side > -9223372036854775808 { grow(square) } else { square.side } } else { square.side }")
    |>.replace "op Side: <" "op Side: < op Side: >"
    |>.replace "requires square.side < 9223372036854775807"
      "requires square.side < 9223372036854775807 requires square.side > -9223372036854775808"

#guard ids nestedGuards == []
#guard ids ((nestedGuards.replace "op Side: >" "op Side: >=")
  |>.replace "if square.side > " "if square.side >= ") == ["K4"]

#guard ids ((guardedGrow "square.side < 9223372036854775807" " { grow(square) } else { square.side }")
  |>.replace "type Square: (side: Side)" "type Size: (side: Side) type Square: (size: Size)"
  |>.replace "square.side" "square.size.side") == []

#guard ids ((guardedGrow "square.side < 9223372036854775807" " { grow(other) } else { square.side }")
  |>.replace "run(square: Square)" "run(square: Square, other: Square)") == ["K4"]
#guard ids ((guardedGrow "square.side < 9223372036854775807" " { grow(square) } else { square.side }")
  |>.replace "type Square: (side: Side)" "type Square: (side: Side, other: Side)"
  |>.replace "if square.side <" "if square.other <") == ["K4"]
#guard ids ((guardedGrow "square.side < 9223372036854775807" " { grow(square) } else { square.side }")
  |>.replace "return if square.side < 9223372036854775807 { grow(square) } else { square.side }"
    "let selected: Side = if square.side < 9223372036854775807 { square.side } else { 0 } return grow(square) - selected"
  |>.replace "op Side: +" "op Side: + op Side: -") == ["K4"]

def guardedRecord (operator limit shift : String) :=
  "type Side: long op Side: " ++ operator ++ " op Side: + op Side: - type Square: (side: Side) " ++
  "fn restore(square: Square): Square ensures result.side <= 9223372036854775807 " ++
  "{ return if square.side " ++ operator ++ " " ++ limit ++
  " { (side = square.side " ++ shift ++ ") } else { square } } " ++
  "entry fn run(square: Square): Square { return restore(square) }"

#guard ids (guardedRecord "<" "9223372036854775807" "+ 1 - 1") == []
#guard ids (guardedRecord "<=" "9223372036854775807" "+ 1 - 1") == ["K6"]
#guard ids (guardedRecord ">" "-9223372036854775808" "- 1 + 1") == []
#guard ids (guardedRecord ">=" "-9223372036854775808" "- 1 + 1") == ["K6"]

#guard ids ((guardedGrow "square.side < 9223372036854775807" " { grow(square) } else { square.side }")
  |>.replace "return if square.side < 9223372036854775807 { grow(square) } else { square.side }"
    "let selected: Square = if square.side < 9223372036854775807 { square } else { (side = 2) } return grow(selected)") == []
#guard ids ((guardedGrow "square.side < 9223372036854775807" " { grow(square) } else { square.side }")
  |>.replace "return if square.side < 9223372036854775807 { grow(square) } else { square.side }"
    "let selected: Square = if square.side < 9223372036854775807 { square } else { (side = 9223372036854775807) } return grow(selected)") == ["K4"]
#guard ids ((guardedGrow "square.side > -9223372036854775808" " { grow(square) } else { square.side }" false ">")
  |>.replace "requires square.side < 9223372036854775807" "requires square.side > -9223372036854775808"
  |>.replace "op Side: +" "op Side: -"
  |>.replace "square.side + 1" "square.side - 1") == []

def guardSource (declarations binding : String) (receiver : String := "localSquare") :=
  "type Side: long op Side: < op Side: + type Square: (side: Side) " ++ declarations ++
  " fn grow(square: Square): Side requires square.side < 9223372036854775807 { return square.side + 1 } " ++
  "entry fn run(square: Square): Side { " ++ binding ++ " return if " ++ receiver ++
  ".side < 9223372036854775807 { grow(" ++ receiver ++ ") } else { " ++ receiver ++ ".side } }"

def helperRecord := "fn load(square: Square): Square { return square }"
def loadRecord := "let localSquare: Square = load(square)"
def platformRecord := "platform Store { fn load(): Square }"
def guardReply :=
  (guardSource platformRecord "let localSquare: Square = Store.load()")
    |>.replace "run(square: Square): Side" "run(): Side needs { Store }"

#guard ids (guardSource "" "" "square") == []
#guard ids ((guardSource "" "let localSquare: Square = (side = 9223372036854775807)")
  |>.replace "entry fn run(square: Square)" "entry fn run()") == []
#guard ids (guardSource helperRecord loadRecord) == []
#guard ids (guardSource helperRecord (loadRecord ++ " let alias: Square = localSquare") "alias") == []
#guard ids guardReply == []
#guard ids (guardReply.replace "op Side: <" "op Side: <=" |>.replace "localSquare.side < " "localSquare.side <= ") == ["K4"]
#guard ids ((guardSource helperRecord loadRecord).replace
  "{ grow(localSquare) } else { localSquare.side }"
  "{ localSquare.side } else { grow(localSquare) }") == ["K4"]
#guard ids ((guardSource helperRecord loadRecord).replace
  "{ grow(localSquare) } else { localSquare.side }"
  "{ let updated: Square = (side = 9223372036854775807) grow(updated) } else { localSquare.side }") == ["K4"]
#guard ids ((guardSource helperRecord loadRecord).replace
  "return if localSquare.side < 9223372036854775807 { grow(localSquare) } else { localSquare.side }"
  "let original: Side = if localSquare.side < 9223372036854775807 { localSquare.side } else { square.side } return grow(localSquare) + original") == ["K4"]
#guard ids (guardReply.replace "fn grow(square: Square): Side" "fn (square: Square) grow(): Side"
  |>.replace "grow(localSquare)" "localSquare.grow()") == []
#guard ids ((guardSource helperRecord loadRecord).replace "type Square: (side: Side)"
    "type Size: (side: Side) type Square: (size: Size)" |>.replace "square.side" "square.size.side"
    |>.replace "localSquare.side" "localSquare.size.side") == []

#guard ids ((guardSource helperRecord loadRecord).replace "{ grow(localSquare) } else"
  "{ let alias: Square = localSquare grow(alias) } else") == []
#guard ids ((guardSource helperRecord loadRecord).replace "op Side: <" "op Side: >="
  |>.replace "localSquare.side < " "localSquare.side >= "
  |>.replace "{ grow(localSquare) } else { localSquare.side }" "{ localSquare.side } else { grow(localSquare) }") == []
#guard ids (guardReply.replace "op Side: <" "op Side: >" |>.replace "op Side: +" "op Side: -"
  |>.replace "requires square.side < 9223372036854775807" "requires square.side > -9223372036854775808"
  |>.replace "square.side + 1" "square.side - 1"
  |>.replace "localSquare.side < 9223372036854775807" "localSquare.side > -9223372036854775808") == []

def returnedLoadedScalar :=
  (guardedLongField "<" "9223372036854775807" "square.side + 1 - 1")
    |>.replace "fn restore" (helperRecord ++ " fn restore")
    |>.replace "{ return if square.side <"
      "{ let localSquare: Square = load(square) return if localSquare.side <"
    |>.replace "{ square.side + 1 - 1 } else { square.side }"
      "{ localSquare.side + 1 - 1 } else { localSquare.side }"

#guard ids returnedLoadedScalar == []
#guard ids (returnedLoadedScalar.replace "fn restore(square: Square): Side"
  "fn restore(square: Square): Side requires square.side >= -9223372036854775808") == []
#guard ids ((returnedLoadedScalar.replace "return if localSquare.side"
  "let answer: Side = if localSquare.side"
  |>.replace "else { localSquare.side } }" "else { localSquare.side } return answer }")) == []


def returnedLoadedRecord :=
  (guardedRecord ">" "-9223372036854775808" "- 1 + 1")
    |>.replace "fn restore" (helperRecord ++ " fn restore")
    |>.replace "{ return if square.side >"
      "{ let localSquare: Square = load(square) return if localSquare.side >"
    |>.replace "{ (side = square.side - 1 + 1) } else { square }"
      "{ (side = localSquare.side - 1 + 1) } else { localSquare }"

#guard ids returnedLoadedRecord == []
#guard ids (returnedLoadedRecord.replace "op Side: >" "op Side: >="
  |>.replace "localSquare.side > " "localSquare.side >= ") == ["K6"]

end ButtermilkTest.FieldRanges
