import Buttermilk.Valid

namespace Buttermilk

/-- The signed input range of a Buttermilk `long`. -/
def InSignedLong (value : Int) : Prop :=
  longMin ≤ value ∧ value ≤ longMax

instance (value : Int) : Decidable (InSignedLong value) :=
  inferInstanceAs (Decidable (longMin ≤ value ∧ value ≤ longMax))

/-- A signed 64-bit input survives encoding as a target word and decoding. -/
theorem int64_represents_long {value : Int} (fits : InSignedLong value) :
    (Int64.ofInt value).toInt = value := by
  unfold InSignedLong longMin longMax at fits
  apply Int64.toInt_ofInt_of_le <;> omega

end Buttermilk
