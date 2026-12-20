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

end ButtermilkTest.Verification
