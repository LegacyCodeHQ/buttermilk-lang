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

end ButtermilkTest.FieldRanges
