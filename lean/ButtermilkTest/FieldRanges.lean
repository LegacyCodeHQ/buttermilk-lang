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

end ButtermilkTest.FieldRanges
