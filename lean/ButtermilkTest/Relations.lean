import ButtermilkTest.Verification

namespace ButtermilkTest.Verification

def withdrawal (args : String) :=
  "type Money: int in 0..<10 " ++
  "fn withdraw(balance: Money, amount: Money): Money unwraps Money " ++
  "requires amount > 0 requires amount <= balance ensures result >= 0 " ++
  "{ return Money(balance - amount) } entry fn run(): Money { return withdraw(" ++ args ++ ") }"

#guard ids (withdrawal "5, 3") == []
#guard ids (withdrawal "5, 5") == []
#guard ids (withdrawal "3, 5") == ["K4"]
#guard ids (withdrawal "5, 0") == ["K4"]
#guard ids ((withdrawal "5, 3").replace "balance - amount" "amount - balance") == ["K5", "K8"]
#guard ids ((withdrawal "5, 3").replace "amount <= balance" "amount <= missing") == ["K2"]

def window (n : String) :=
  "type Minute: int type Now: (minute: Minute) op Minute: - " ++
  "fn elapsed(start: Minute, now: Now): Minute requires start <= now.minute " ++
  "{ return now.minute - start } entry fn run(): Minute { return elapsed(" ++ n ++ ", (minute = 20)) }"
#guard ids (window "20") == []
#guard ids (window "21") == ["K4"]

def forwardedPair (args : String) :=
  "type Units: int op Units: - " ++
  "fn delta(x: Units, y: Units): Units requires y <= x { return x - y } " ++
  "fn wrapper(a: Units, b: Units): Units requires b <= a { return delta(" ++ args ++ ") } " ++
  "entry fn run(): Units { return wrapper(10, 1) }"

#guard ids (forwardedPair "a, b") == []
#guard ids (forwardedPair "b, a") == ["K4"]
#guard ids ((forwardedPair "a, b").replace "requires b <= a" "") == ["K4"]
#guard ids ((forwardedPair "a, b").replace "requires b <= a" "requires b >= a") == ["K4", "K4"]
#guard ids ((window "15").replace "now.minute {" "now.missing {") == ["K2"]
#guard ids ((window "15").replace "start <= now.minute" "start > now.minute") == ["K4"]
#guard ids ((window "15").replace "start <= now.minute" "start == now.minute") == ["K4"]
#guard ids ((window "15").replace "start <= now.minute" "start != now.minute") == []

def viaHelper := "type Minute: int type Now: (minute: Minute, other: Minute) op Minute: - " ++
  "fn start(minute: Minute): Minute ensures result <= minute { return minute } " ++
  "fn elapsed(first: Minute, now: Now): Minute requires first <= now.minute " ++
  "{ return now.other - first } " ++
  "entry fn run(now: Now): Minute { let first: Minute = start(now.minute) return elapsed(first, now) }"

#guard ids viaHelper == []
#guard ids (viaHelper.replace "ensures result <= minute" "") == ["K4"]
#guard ids ((viaHelper.replace "start(now.minute)" "start(now.other)").replace
  "return now.other" "return now.minute") == ["K4"]

#guard ids "type N: int op N: - entry fn run(x: N, y: N): N requires x >= y { return x - y }" == ["K2"]
#guard ids ("type A: int type B: int op B: <= " ++
  "fn pick(x: A, y: B): A requires x < y { return if y <= 1 { x } else { 0 } } " ++
  "entry fn run(): A { return pick(1, 2) }") == ["K2"]

def guardedRelation (condition yes no : String) (method : Bool := false) (strict : Bool := false) :=
  "type Amount: long type Stock: (available: Amount) op Amount: + " ++
  ((["<", "<=", ">", ">="].filter fun op =>
      ((condition ++ " " ++ yes ++ " " ++ no).splitOn " ").contains op).foldl
      (fun text op => text ++ "op Amount: " ++ op ++ " ") "") ++
  (if method then "fn (stock: Stock) take(quantity: Amount): Amount " else
    "fn take(quantity: Amount, stock: Stock): Amount ") ++
  "requires quantity " ++ (if strict then "<" else "<=") ++ " stock.available { return quantity + stock.available } " ++
  "entry fn run(quantity: Amount, stock: Stock): Amount { return if " ++ condition ++
  " { " ++ yes ++ " } else { " ++ no ++ " } }"

#guard ids (guardedRelation "quantity <= stock.available" "take(quantity, stock)" "0") == []
#guard ids (guardedRelation "stock.available >= quantity" "take(quantity, stock)" "0") == []
#guard ids (guardedRelation "stock.available < quantity" "0" "take(quantity, stock)") == []
#guard ids (guardedRelation "quantity <= stock.available" "stock.take(quantity)" "0" true) == []
#guard ids (guardedRelation "quantity <= stock.available" "0" "take(quantity, stock)") == ["K4"]
#guard ids (guardedRelation "quantity <= stock.available" "take(quantity, stock)" "0" false true) == ["K4"]
#guard ids (guardedRelation "quantity < stock.available" "take(quantity, stock)" "0" false true) == []

def chainedRelation :=
  (guardedRelation "quantity <= reserved" "if reserved < stock.available { take(quantity, stock) } else { 0 }"
    "0" false true).replace "entry fn run(quantity: Amount, stock: Stock)"
    "entry fn run(quantity: Amount, reserved: Amount, stock: Stock)"

#guard ids chainedRelation == []
#guard ids (chainedRelation.replace "op Amount: < " ""
  |>.replace "if reserved < stock.available" "if reserved <= stock.available") == ["K4"]
#guard ids (guardedRelation "quantity <= stock.available"
  "let copy: Stock = stock let amount: Amount = quantity take(amount, copy)" "0") == []
#guard ids ((guardedRelation "quantity <= copy.available" "take(quantity, stock)" "0").replace
  "{ return if" "{ let copy: Stock = stock return if") == []
#guard ids (guardedRelation "quantity <= stock.available"
  "let updated: Stock = (available = 0) take(quantity, updated)" "0") == ["K4"]
#guard ids ((guardedRelation "quantity <= stock.available" "quantity" "stock.available").replace
  "{ return if quantity <= stock.available { quantity } else { stock.available } }"
  "{ let amount: Amount = if quantity <= stock.available { quantity } else { stock.available } return take(quantity, stock) + amount }"
) == ["K4"]

#guard ids (guardedRelation "quantity >= stock.available" "0" "take(quantity, stock)" false true) == []
#guard ids ((guardedRelation "quantity <= stock.available" "take(quantity, stock)" "0")
  |>.replace "entry fn run(quantity: Amount, stock: Stock)" "type Order: (quantity: Amount) entry fn run(order: Order, stock: Stock)"
  |>.replace "if quantity <=" "if order.quantity <="
  |>.replace "take(quantity, stock) } else" "take(order.quantity, stock) } else") == []
#guard ids ((guardedRelation "quantity <= stock.available" "take(quantity, stock)" "0")
  |>.replace "entry fn run(quantity: Amount, stock: Stock)" "type Depot: (stock: Stock) entry fn run(quantity: Amount, depot: Depot)"
  |>.replace "if quantity <= stock.available" "if quantity <= depot.stock.available"
  |>.replace "take(quantity, stock) } else" "take(quantity, depot.stock) } else") == []
def mixedRequirement :=
  "type Amount: long type Stock: (available: Amount) op Amount: + op Amount: <= " ++
  "fn take(quantity: Amount, stock: Stock): Amount requires quantity <= stock.available " ++
  "{ return quantity + stock.available } " ++
  "fn schedule(quantity: Amount, reserved: Amount, stock: Stock): Amount " ++
  "requires quantity <= reserved { return if reserved <= stock.available { take(quantity, stock) } else { 0 } } " ++
  "entry fn run(): Amount { return schedule(1, 2, (available = 3)) }"

#guard ids mixedRequirement == []
#guard ids (mixedRequirement.replace "requires quantity <= reserved" "") == ["K4"]
#guard ids (mixedRequirement.replace "requires quantity <= stock.available" "requires quantity < stock.available") == ["K4"]
#guard ids ((mixedRequirement.replace "op Amount: <=" "op Amount: <")
  |>.replace "if reserved <= stock.available" "if reserved < stock.available"
  |>.replace "requires quantity <= stock.available" "requires quantity < stock.available") == []

def mixedHelper :=
  "type Amount: long type Stock: (available: Amount) op Amount: + op Amount: <= " ++
  "fn cap(reserved: Amount): Amount requires reserved >= 0 ensures result <= reserved { return reserved } " ++
  "fn take(quantity: Amount, stock: Stock): Amount requires quantity <= stock.available " ++
  "{ return quantity + stock.available } " ++
  "fn schedule(reserved: Amount, stock: Stock): Amount requires reserved >= 0 " ++
  "{ return if reserved <= stock.available { let quantity: Amount = cap(reserved) " ++
  "let alias: Amount = quantity take(alias, stock) } else { 0 } } " ++
  "entry fn run(): Amount { return schedule(2, (available = 3)) }"

#guard ids mixedHelper == []
#guard ids (mixedHelper.replace "ensures result <= reserved" "ensures result < reserved") == ["K5", "K4"]
#guard ids (mixedHelper.replace "ensures result <= reserved" "") == ["K4"]
#guard ids (mixedHelper.replace "stock: Stock): Amount requires reserved >= 0"
  "stock: Stock): Amount") == ["K4", "K4"]
#guard ids (mixedHelper.replace "requires quantity <= stock.available" "requires quantity < stock.available") == ["K4"]
#guard ids ((mixedHelper.replace "fn take"
  "fn copy(value: Amount): Amount ensures result <= value { return value } fn take")
  |>.replace "let alias: Amount = quantity" "let alias: Amount = copy(quantity)") == []

#guard ids ((mixedHelper.replace "fn cap(reserved: Amount)" "fn (reserved: Amount) cap()")
  |>.replace "cap(reserved)" "reserved.cap()") == []

def helperWithRelation :=
  (mixedHelper.replace "type Amount: long" "type Amount: long in 0..<10")
  |>.replace "cap(reserved: Amount): Amount requires reserved >= 0 ensures result <= reserved { return reserved }"
    ("cap(reserved: Amount, limit: Amount): Amount requires reserved >= 0 requires reserved <= limit ensures result <= reserved " ++
     "{ return if reserved <= limit { reserved } else { reserved } }")
  |>.replace "op Amount: + " ""
  |>.replace "{ return quantity + stock.available }"
    "{ return if quantity <= stock.available { quantity } else { stock.available } }"
  |>.replace "cap(reserved)" "cap(reserved, stock.available)"

#guard ids helperWithRelation == []
#guard ids (helperWithRelation.replace "cap(reserved, stock.available)" "cap(reserved, 0)") == ["K4", "K4"]

#guard ids ((mixedHelper.replace "stock: Stock): Amount requires reserved >= 0"
  "stock: Stock): Amount")
  |>.replace "return if reserved <= stock.available" "return if 0 <= reserved { if reserved <= stock.available"
  |>.replace "else { 0 } } entry" "else { 0 } } else { 0 } } entry") == []
#guard ids ((mixedHelper.replace
  "return if reserved <= stock.available { let quantity: Amount = cap(reserved) let alias: Amount = quantity take(alias, stock) } else { 0 }"
  "let quantity: Amount = cap(reserved) let selected: Amount = if reserved <= stock.available { 1 } else { 0 } return take(quantity, stock) + selected")) == ["K4"]
#guard ids ((mixedHelper.replace "fn schedule(reserved: Amount, stock: Stock): Amount requires reserved >= 0"
    "type Budget: (reserved: Amount) type Request: (budget: Budget) fn schedule(request: Request, stock: Stock): Amount requires request.budget.reserved >= 0")
  |>.replace "if reserved <= stock.available" "if request.budget.reserved <= stock.available"
  |>.replace "cap(reserved) let alias" "cap(request.budget.reserved) let alias"
  |>.replace "schedule(2, (available = 3))" "schedule((budget = (reserved = 2)), (available = 3))") == []

-- Check the verifier directly for fixtures that only use an input in a contract.
private def returnIds (source : String) : List String :=
  match ButtermilkText.parseProgram source with
  | .error e => [e.id.code]
  | .ok file => (Buttermilk.verify file).map (·.id.code)

def returnFromRequirement :=
  "type Amount: long " ++
  "fn reserve(quantity: Amount, available: Amount): Amount requires quantity <= available " ++
  "ensures result <= available { return quantity }"

#guard returnIds returnFromRequirement == []
#guard returnIds (returnFromRequirement.replace "result <= available" "result < available") == ["K5"]

#guard returnIds ((returnFromRequirement.replace "quantity <= available" "quantity < available")
  |>.replace "result <= available" "result < available") == []
#guard returnIds ((returnFromRequirement.replace "quantity <= available" "quantity == available")
  |>.replace "result <= available" "result == available") == []

def returnFromBranches :=
  "type Amount: long type Stock: (available: Amount) op Amount: <= " ++
  "fn cap(quantity: Amount, stock: Stock): Amount ensures result <= stock.available " ++
  "{ return if quantity <= stock.available { let alias: Amount = quantity alias } else { stock.available } } " ++
  "entry fn run(quantity: Amount, stock: Stock): Amount { return cap(quantity, stock) }"

#guard ids returnFromBranches == []
#guard ids ((returnFromBranches.replace "if quantity <= stock.available" "if stock.available >= quantity")
  |>.replace "op Amount: <=" "op Amount: >=") == []
#guard ids (returnFromBranches.replace "else { stock.available }" "else { quantity }") == ["K5"]
#guard ids (returnFromBranches.replace "result <= stock.available" "result < stock.available") == ["K5"]

#guard ids (returnFromBranches.replace
  "entry fn run(quantity: Amount, stock: Stock): Amount { return cap(quantity, stock) }"
  ("fn reserve(quantity: Amount, stock: Stock): Amount ensures result <= stock.available " ++
   "{ let original: Stock = stock let bounded: Amount = cap(quantity, original) return bounded } " ++
   "entry fn run(quantity: Amount, stock: Stock): Amount { return reserve(quantity, stock) }")) == []

def returnFromScalarBranches :=
  "type Amount: long op Amount: <= " ++
  "fn cap(quantity: Amount, available: Amount): Amount ensures result <= available " ++
  "{ return if quantity <= available { quantity } else { available } } " ++
  "entry fn run(quantity: Amount, available: Amount): Amount { return cap(quantity, available) }"

#guard ids returnFromScalarBranches == []
#guard ids (returnFromScalarBranches.replace "else { available }" "else { quantity }") == ["K5"]
#guard ids (returnFromScalarBranches.replace
  "entry fn run(quantity: Amount, available: Amount): Amount { return cap(quantity, available) }"
  ("fn bound(quantity: Amount, available: Amount): Amount ensures result <= available " ++
   "{ let bounded: Amount = cap(quantity, available) " ++
   "return if quantity <= available { bounded } else { available } } " ++
   "entry fn run(quantity: Amount, available: Amount): Amount { return bound(quantity, available) }")) == []

def returnFromHelper :=
  "type Amount: long " ++
  "fn limit(amount: Amount): Amount requires amount >= 0 ensures result <= amount { return amount } " ++
  "fn reserve(quantity: Amount, available: Amount): Amount requires quantity >= 0 requires quantity <= available " ++
  "ensures result <= available { let bounded: Amount = limit(quantity) let alias: Amount = bounded return alias }"

#guard returnIds returnFromHelper == []
#guard returnIds ((returnFromHelper.replace "requires amount >= 0 ensures result <= amount"
    "requires amount >= 0 requires amount <= ceiling ensures result <= amount")
  |>.replace "limit(amount: Amount)" "limit(amount: Amount, ceiling: Amount)"
  |>.replace "limit(quantity)" "limit(quantity, available)") == []
#guard (returnIds (returnFromHelper.replace "requires quantity >= 0 " "")).contains "K5"
#guard (returnIds (returnFromHelper.replace "ensures result <= amount " "")).contains "K5"
#guard (returnIds (returnFromHelper.replace "ensures result <= amount" "ensures result < amount")).contains "K5"

def directReturnedHelper :=
  returnFromHelper.replace
    "let bounded: Amount = limit(quantity) let alias: Amount = bounded return alias"
    "return limit(quantity)"

#guard returnIds directReturnedHelper == []
#guard (returnIds (directReturnedHelper.replace "requires quantity >= 0 " "")).contains "K5"
#guard returnIds ((directReturnedHelper.replace "fn limit(amount: Amount)" "fn (amount: Amount) limit()")
  |>.replace "limit(quantity)" "quantity.limit()") == []

def matchedReturn :=
  "type Amount: long type Stock: (available: Amount) type Mode: useQuantity | useAvailable op Amount: <= " ++
  "fn cap(mode: Mode, quantity: Amount, stock: Stock): Amount ensures result <= stock.available " ++
  "{ return match mode { useQuantity => if quantity <= stock.available { quantity } else { stock.available } " ++
  "useAvailable => stock.available } } " ++
  "entry fn run(mode: Mode, quantity: Amount, stock: Stock): Amount { return cap(mode, quantity, stock) }"

#guard ids matchedReturn == []
#guard ids (matchedReturn.replace "useAvailable => stock.available" "useAvailable => quantity") == ["K5"]

def savedConditional :=
  returnFromBranches.replace
    "return if quantity <= stock.available { let alias: Amount = quantity alias } else { stock.available }"
    ("let selected: Amount = if quantity <= stock.available { quantity } else { stock.available } " ++
     "let alias: Amount = selected return alias")

#guard ids savedConditional == []
#guard ids (savedConditional.replace "else { stock.available }" "else { quantity }") == ["K5"]

def returnedNestedProjection :=
  "type Amount: long type Stock: (available: Amount) type Depot: (stock: Stock) op Amount: <= " ++
  "fn cap(quantity: Amount, stock: Stock): Amount ensures result <= stock.available " ++
  "{ return if quantity <= stock.available { quantity } else { stock.available } } " ++
  "fn reserve(quantity: Amount, depot: Depot): Amount ensures result <= depot.stock.available " ++
  "{ return cap(quantity, depot.stock) } " ++
  "entry fn run(quantity: Amount, depot: Depot): Amount { return reserve(quantity, depot) }"

#guard ids returnedNestedProjection == []
#guard ids (returnedNestedProjection.replace "result <= depot.stock.available" "result < depot.stock.available") == ["K5"]

def returnBeforeLimit :=
  "type Amount: long type Stock: (available: Amount) " ++
  "fn cap(quantity: Amount, stock: Stock): Amount requires quantity < stock.available " ++
  "ensures result <= stock.available - 1 { return quantity }"

#guard returnIds returnBeforeLimit == []
#guard returnIds (returnBeforeLimit.replace "quantity < stock.available" "quantity <= stock.available") == ["K5"]
#guard returnIds (returnBeforeLimit.replace "stock.available - 1" "stock.available - 2") == ["K5"]
#guard returnIds ((returnBeforeLimit.replace "quantity < stock.available" "quantity <= stock.available")
  |>.replace "result <= stock.available - 1" "result < stock.available + 1") == []

def returnBeforeReserved :=
  returnBeforeLimit.replace "stock: Stock)" "stock: Stock, reserved: Amount)"
    |>.replace "requires quantity < stock.available" "requires quantity < stock.available requires reserved == 1"
    |>.replace "stock.available - 1" "stock.available - reserved"

#guard returnIds returnBeforeReserved == []
#guard returnIds (returnBeforeReserved.replace "reserved == 1" "reserved >= 1") == ["K5"]

def returnBeforeRangedReserved :=
  returnBeforeReserved.replace "reserved == 1" "reserved <= 1"

#guard returnIds returnBeforeRangedReserved == []
#guard returnIds (returnBeforeRangedReserved.replace "reserved <= 1" "reserved <= 2") == ["K5"]
#guard returnIds (returnBeforeRangedReserved.replace "quantity < stock.available" "quantity <= stock.available") == ["K5"]

def branchShift :=
  "type Amount: long type Stock: (available: Amount) op Amount: <= " ++
  "fn cap(quantity: Amount, stock: Stock, reserved: Amount): Amount " ++
  "requires quantity < stock.available ensures result <= stock.available - reserved " ++
  "{ return if reserved <= 1 { quantity } else { if reserved <= 1 { stock.available } else { quantity } } }"

-- The outer guard helps only its true arm.
#guard returnIds branchShift == ["K5"]

def twoShiftBranches :=
  "type Amount: long type Stock: (available: Amount) op Amount: <= " ++
  "fn cap(quantity: Amount, stock: Stock, reserved: Amount): Amount " ++
  "requires quantity < stock.available requires reserved <= 1 ensures result <= stock.available - reserved " ++
  "{ return if reserved <= 0 { stock.available } else { quantity } } " ++
  "entry fn run(): Amount { return cap(2, (available = 3), 1) }"

#guard ids twoShiftBranches == []
#guard ids (twoShiftBranches.replace "if reserved <= 0" "if reserved <= 1") == ["K5"]

#guard returnIds ((returnBeforeRangedReserved.replace "quantity < stock.available" "quantity > stock.available")
  |>.replace "result <= stock.available - reserved" "result >= stock.available + reserved") == []
#guard returnIds (((returnBeforeRangedReserved.replace "quantity < stock.available" "quantity > stock.available")
  |>.replace "result <= stock.available - reserved" "result >= stock.available + reserved")
  |>.replace "reserved <= 1" "reserved <= 2") == ["K5"]

def shiftedHelper :=
  "type Amount: long type Stock: (available: Amount) op Amount: < " ++
  "fn cap(quantity: Amount, stock: Stock): Amount requires quantity < stock.available " ++
  "ensures result <= stock.available - 1 " ++
  "{ return if quantity < stock.available { quantity } else { quantity } } " ++
  "fn ship(quantity: Amount, stock: Stock): Amount requires quantity < stock.available " ++
  "{ return if quantity < stock.available { quantity } else { stock.available } } " ++
  "fn schedule(quantity: Amount, stock: Stock): Amount requires quantity < stock.available " ++
  "{ let bounded: Amount = cap(quantity, stock) let alias: Amount = bounded return ship(alias, stock) } " ++
  "entry fn run(): Amount { return schedule(2, (available = 3)) }"

#guard ids shiftedHelper == []
def shiftedDirect := shiftedHelper.replace
  "let bounded: Amount = cap(quantity, stock) let alias: Amount = bounded return ship(alias, stock)"
  "return ship(cap(quantity, stock), stock)"

#guard ids shiftedDirect == []
#guard ids (shiftedDirect.replace "stock.available - 1" "stock.available - 0") == ["K4"]
#guard ids (shiftedDirect.replace "fn cap(quantity: Amount, stock: Stock): Amount requires"
  "fn cap(quantity: Amount, stock: Stock): Amount requires quantity >= 0 requires") == ["K4", "K4"]
#guard ids (shiftedHelper.replace "stock.available - 1" "stock.available - 0") == ["K4"]
#guard ids ((shiftedHelper.replace "fn cap(quantity: Amount, stock: Stock): Amount requires"
  "fn cap(quantity: Amount, stock: Stock): Amount requires quantity >= 0 requires")) == ["K4", "K4"]

def shiftedCallerReturn :=
  "type Amount: long type Stock: (available: Amount) op Amount: < " ++
  "fn cap(quantity: Amount, stock: Stock): Amount requires quantity < stock.available " ++
  "ensures result <= stock.available - 1 " ++
  "{ return if quantity < stock.available { quantity } else { quantity } } " ++
  "fn schedule(quantity: Amount, stock: Stock): Amount requires quantity < stock.available " ++
  "ensures result < stock.available { let bounded: Amount = cap(quantity, stock) return bounded } " ++
  "entry fn run(): Amount { return schedule(2, (available = 3)) }"

#guard ids shiftedCallerReturn == []
#guard ids (shiftedCallerReturn.replace "let bounded: Amount = cap(quantity, stock) return bounded"
  "return cap(quantity, stock)") == []
#guard ids (shiftedCallerReturn.replace "stock.available - 1" "stock.available - 0") == ["K5"]

def rangedShiftedHelper :=
  shiftedHelper
  |>.replace "fn cap(quantity: Amount, stock: Stock)" "fn cap(quantity: Amount, stock: Stock, slack: Amount)"
  |>.replace "ensures result <= stock.available - 1"
    "requires slack >= 0 requires slack <= 1 ensures result < stock.available + slack"
  |>.replace "return if quantity < stock.available { quantity } else { quantity }"
    "return if slack < quantity { if quantity < stock.available { quantity } else { quantity } } else { quantity }"
  |>.replace "fn ship(quantity: Amount, stock: Stock): Amount requires quantity < stock.available"
    "fn ship(quantity: Amount, stock: Stock): Amount requires quantity <= stock.available"
  |>.replace "cap(quantity, stock)" "cap(quantity, stock, 1)"

#guard ids rangedShiftedHelper == []
#guard ids (rangedShiftedHelper.replace "requires slack <= 1" "requires slack <= 2") == ["K4"]

def twiceShifted :=
  "type Amount: int op Amount: - " ++
  "fn step(amount: Amount): Amount requires amount >= 1 ensures result + 1 == amount " ++
  "{ return amount - 1 } " ++
  "fn twice(amount: Amount): Amount requires amount >= 2 ensures result <= amount - 2 " ++
  "{ let first: Amount = step(amount) return step(first) } " ++
  "entry fn run(): Amount { return twice(5) }"

#guard ids twiceShifted == []
#guard ids (twiceShifted.replace "return step(first)" "return first") == ["K5"]
#guard ids (twiceShifted.replace "result <= amount - 2" "result <= amount - 3") == ["K5"]
#guard ids (twiceShifted.replace "return step(first)" "let second: Amount = step(first) let alias: Amount = second return alias") == []
#guard ids (twiceShifted.replace "requires amount >= 2" "requires amount >= 1") == ["K4", "K5"]

def fieldGap :=
  "type Amount: long type Stock: (available: Amount) op Amount: < " ++
  "fn cap(quantity: Amount, reserve: Amount, stock: Stock): Amount " ++
  "requires quantity < reserve requires reserve < stock.available ensures result <= stock.available - 2 " ++
  "{ return if quantity < reserve { if reserve < stock.available { quantity } else { quantity } } else { quantity } } " ++
  "fn relay(quantity: Amount, reserve: Amount, stock: Stock): Amount " ++
  "requires quantity < reserve requires reserve < stock.available ensures result <= stock.available - 2 " ++
  "{ let resultCopy: Amount = cap(quantity, reserve, stock) return resultCopy } " ++
  "entry fn run(): Amount { return relay(1, 2, (available = 3)) }"

#guard ids fieldGap == []
#guard ids (fieldGap.replace "let resultCopy: Amount = cap(quantity, reserve, stock) return resultCopy"
  "return cap(quantity, reserve, stock)") == []
#guard ids (fieldGap.replace "ensures result <= stock.available - 2 { let resultCopy"
  "ensures result <= stock.available - 3 { let resultCopy") == ["K5"]

def nestedShifted := twiceShifted.replace "let first: Amount = step(amount) return step(first)"
  "return step(step(amount))"

#guard ids nestedShifted == []
#guard ids ((nestedShifted.replace "requires amount >= 2" "requires amount >= 1")
  |>.replace "twice(5)" "twice(1)") == ["K4", "K5"]
#guard ids (nestedShifted.replace "result <= amount - 2" "result <= amount - 3") == ["K5"]
#guard ids ((nestedShifted.replace "requires amount >= 2" "requires amount >= 3")
  |>.replace "result <= amount - 2" "result <= amount - 3"
  |>.replace "step(step(amount))" "step(step(step(amount)))") == []

def nestedRelationalReturn :=
  shiftedDirect
  |>.replace "fn ship(quantity: Amount, stock: Stock): Amount requires quantity < stock.available"
    "fn ship(quantity: Amount, stock: Stock): Amount requires quantity < stock.available ensures result < stock.available"
  |>.replace "{ return if quantity < stock.available { quantity } else { stock.available } }"
    "{ return if quantity < stock.available { quantity } else { quantity } }"
  |>.replace "fn schedule(quantity: Amount, stock: Stock): Amount requires quantity < stock.available"
    "fn schedule(quantity: Amount, stock: Stock): Amount requires quantity < stock.available ensures result < stock.available"

#guard ids nestedRelationalReturn == []
#guard ids (nestedRelationalReturn.replace "stock.available - 1" "stock.available - 0") == ["K5", "K4"]

end ButtermilkTest.Verification
