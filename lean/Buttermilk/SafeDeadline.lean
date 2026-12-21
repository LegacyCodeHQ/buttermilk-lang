import Buttermilk.Symbolic

namespace Buttermilk.Symbolic
open IR

private theorem exactSum (a d : Int) (low : -9223372036854775808 ≤ a)
    (pos : 0 ≤ d) (safe : a ≤ 9223372036854775807 - d) :
    wrapInteger true (a + d) = a + d := by
  change (Int64.ofInt (a + d)).toInt = _
  rw [Int64.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two <;> unfold Int64.size <;> omega

/-- A guarded long deadline agrees with mathematical addition, even when
the mathematical deadline itself is outside the clock's range. -/
def safeDeadline (p : Program) (name : String) (args : List Result) (d : Int)
    (yes no : Result) : Except String { _u : Unit //
      ∀ (start clock : Int) (σ : Sub), -9223372036854775808 ≤ start → clock ≤ 9223372036854775807 →
      σ "$start" = .number start → σ "$clock" = .number clock →
      σ "#deadline" = .number (start + d) →
      ∃ f, p.functions.find? (·.name == name) = some f ∧
        RunsBodyIR p [] f.returnValue (bindNames f.params (args.map (inst σ))) f.steps []
          (inst σ (if start + d ≤ clock then yes else no)) } := do
  if pos : 0 ≤ d then
    let n := 9223372036854775807 - d
    let overflow ← certify p { limit := some (n, false) } name args no
    let hit ← certify p { limit := some (n, true), timing := some (d, true) } name args yes
    let miss ← certify p { limit := some (n, true), timing := some (d, false) } name args no
    return ⟨(), by
      intro start clock σ low high hs hc hd
      by_cases safe : start ≤ n
      · have hw := exactSum start d low pos safe
        split
        · rename_i h
          obtain ⟨f, hf, run⟩ := hit.property
          exact ⟨f, hf, run σ (by simp [Premise, hs, hc, hd, hw, safe, h])⟩
        · rename_i h
          obtain ⟨f, hf, run⟩ := miss.property
          exact ⟨f, hf, run σ (by simp [Premise, hs, hc, hd, hw, safe, Int.lt_of_not_ge h])⟩
      · have late : ¬ start + d ≤ clock := by unfold n at safe; omega
        simp only [late, ↓reduceIte]
        obtain ⟨f, hf, run⟩ := overflow.property
        exact ⟨f, hf, run σ (by simp [Premise, hs, Int.lt_of_not_ge safe])⟩⟩
  throw "expected a nonnegative delay"
end Buttermilk.Symbolic
