import ButtermilkText
import Buttermilk
import ButtermilkTest.Verification
import ButtermilkTest.Format
import ButtermilkTest.IR

/-! A type stored as an integer limited to a half-open range,
`type Minute: int in 0..<60` (notebook: reference/types). -/

namespace ButtermilkTest.RangedTypes

open Buttermilk ButtermilkText
open ButtermilkTest.Verification (ids errors)
open ButtermilkTest.Format (formatsAs)
open ButtermilkTest.IR (irJson)

def minute (decl : String) (literal : String := "59") (ops : String := "") :=
  decl ++ "\n" ++ ops ++ "entry fn run(): Minute { let m: Minute = " ++ literal ++ " return m }"

-- The reader keeps both endpoints, negative ones too.
#guard (match parseProgram "type Minute: int in 0..<60" with
  | .ok f => f.types.head?.bind (·.limits) |>.map (fun (lo, hi) => (lo.text, hi.text))
  | .error _ => none) == some ("0", "60")
#guard (match parseProgram "type Offset: long in -10..<10" with
  | .ok f => f.types.head?.bind (·.limits) |>.map (fun (lo, hi) => (lo.text, hi.text))
  | .error _ => none) == some ("-10", "10")
#guard ids "type Minute: int in 0..60" == ["P36"]
#guard ids "type Minute: int in 0..<x" == ["P36"]

-- `in type` after a platform type's body is the platform's next type.
#guard ids ("type Minute: int in 0..<60 platform Clock { in type Now: (minute: Minute) in type Shift: int in -5..<5 } " ++
  "entry fn run(now: Now, shift: Shift): Minute { return now.minute }") == ["U11"]

-- A literal is inside the range: the first endpoint is in it, the last is not.
#guard ids (minute "type Minute: int in 0..<60" "59") == []
#guard ids (minute "type Minute: int in 0..<60" "0") == []
#guard ids (minute "type Minute: int in 0..<60" "60") == ["V5"]
#guard ids (minute "type Minute: int in 0..<60" "-1") == ["V5"]
#guard (errors (minute "type Minute: int in 0..<60" "60")).map (·.message) == ["`60` is outside `Minute`'s range"]
#guard ids (minute "type Minute: long in -10..<10" "-10") == []

-- The range is on an integer, ascending, and fits the representation (T12).
#guard ids "type Name: string in 0..<5 entry fn run(): Name { return \"a\" }" == ["T12"]
#guard ids (minute "type Minute: int in 60..<0" "0") == ["T12", "V5"]
#guard ids (minute "type Minute: int in 5..<5" "5") == ["T12", "V5"]
#guard ids (minute "type Minute: int in 0..<2147483648" "5") == []
#guard ids (minute "type Minute: int in 0..<2147483649" "5") == ["T12"]

-- No `+` or `-`, which could leave the range (O2). Comparisons are fine.
#guard ids (minute "type Minute: int in 0..<60" "5" "op Minute: +\n") == ["O2", "U5"]
#guard ids (minute "type Minute: int in 0..<60" "5" "op Minute: -\n") == ["O2", "U5"]
#guard ids ("type Minute: int in 0..<60\nop Minute: <\n" ++
  "entry fn run(m: Minute): Minute { return if m < 30 { 0 } else { 30 } }") == []

-- The formatter keeps the range on the type's line.
#guard formatsAs "type Minute:int in 0..<60\ntype Offset: long in -10 ..< 10\n"
  "type Minute: int in 0..<60\ntype Offset: long in -10..<10\n"

-- The IR carries the endpoints as decimal text.
#guard (irJson (minute "type Minute: int in -10..<60")).contains "\"limits\":{\"from\":\"-10\",\"until\":\"60\"}"
#guard !(irJson (minute "type Minute: int")).contains "limits"

-- The verifier knows a value of a type with a range is in it: a part the platform
-- hands in, a parameter, and a local copied from either.
def slotCall (range : String) (arg : String := "now.minute") (local_ : String := "") :=
  "type Minute: int" ++ range ++ " op Minute: <= platform Clock { in type Now: (minute: Minute) } " ++
  "fn slotStart(minute: Minute): Minute requires minute >= 0 requires minute <= 59 ensures result <= minute " ++
  "{ return if 30 <= minute { 30 } else { 0 } } " ++
  "entry fn tick(now: Now): Minute { " ++ local_ ++ "return slotStart(" ++ arg ++ ") }"

#guard ids (slotCall " in 0..<60") == []
#guard ids (slotCall " in 0..<59") == []
#guard ids (slotCall " in 0..<60" "m" "let m: Minute = now.minute ") == []
#guard ids (slotCall " in 0..<61") == ["K4"]
#guard ids (slotCall " in -1..<60") == ["K4"]
#guard ids (slotCall "") == ["K4", "K4"]
#guard (errors (slotCall " in 0..<61")).map (·.message) ==
  ["cannot establish `minute <= 59` for `slotStart`: the known range is 0 to 60"]
#guard ids ("type Minute: int in 0..<60 " ++
  "fn slotStart(minute: Minute): Minute requires minute >= 0 requires minute <= 59 { return minute } " ++
  "entry fn tick(minute: Minute): Minute { return slotStart(minute) }") == []

-- Inside its own body, a contracted function's parameter starts within its
-- type's range, so the range needs no `requires` repeating it.
def slotBody (range : String) (pre : String := "") :=
  "type Minute: int" ++ range ++ " op Minute: <= " ++
  "fn slotStart(minute: Minute): Minute " ++ pre ++ "ensures result >= 0 ensures result <= minute " ++
  "{ return if 30 <= minute { 30 } else { 0 } } " ++
  "entry fn tick(minute: Minute): Minute { return slotStart(minute) }"

#guard ids (slotBody " in 0..<60") == []
#guard ids (slotBody " in 0..<60" "requires minute >= 0 requires minute <= 59 ") == []
#guard ids (slotBody " in 0..<60" "requires minute <= 40 ") == ["K4"]
#guard ids (slotBody " in -1..<60") == ["K5"]
#guard ids (slotBody "") == ["K5"]

-- The same holds with several parameters.
#guard ids ("type Minute: int in 0..<60 op Minute: <= type Label: string op Label: == " ++
  "fn slot(label: Label, minute: Minute): Minute ensures result >= 0 ensures result <= minute " ++
  "{ return if label == \"x\" { 0 } else if 30 <= minute { 30 } else { 0 } } " ++
  "entry fn tick(label: Label, now: Minute): Minute { return slot(label, now) }") == []

-- A guarantee forwarded through a direct return still holds when the callee's
-- parameter is ranged: the argument's known range must lie within the callee's.
#guard ids ("type Minute: int in 0..<60 op Minute: <= " ++
  "fn slotStart(minute: Minute): Minute ensures result >= 0 { return if 30 <= minute { 30 } else { 0 } } " ++
  "fn slot(minute: Minute): Minute ensures result >= 0 { return slotStart(minute) } " ++
  "entry fn tick(minute: Minute): Minute { return slot(minute) }") == []

end ButtermilkTest.RangedTypes
