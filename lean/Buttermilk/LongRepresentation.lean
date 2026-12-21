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

/-- A wrapped integer always fits signed 64-bit storage. -/
theorem wrapInteger_signed (value : Int) : InSignedLong (wrapInteger true value) := by
  change InSignedLong (Int64.ofInt value).toInt
  exact ⟨(Int64.ofInt value).le_toInt, (Int64.ofInt value).toInt_le⟩

/-- A type stored as long uses signed 64-bit arithmetic. -/
theorem isLong_of_stored {file : File} {name : String} {t : TypeDecl} {rep : Name}
    (found : file.typeNamed? name = some t) (stored : t.body = .stored rep)
    (wide : rep.text = "long") : file.isLong name = true := by
  simp only [File.isLong, Bool.or_eq_true]
  right
  have member := List.mem_of_find?_eq_some found
  have named := List.find?_some found
  exact List.any_eq_true.mpr ⟨t, member, by simp [named, stored, wide]⟩

end Buttermilk
