import Buttermilk.IR

/-!
# TypeScript primitive integer addition

The emitted expression is `(a + b) as T`. The assertion has no runtime effect.
When both operands and their mathematical sum fit in signed 32 bits, rounding
the sum to binary64 preserves its integer value, so the target agrees with IR.
-/

namespace Buttermilk.TypeScriptIntAddition

/-- The portable `int` range. -/
def InSignedInt (value : Int) : Prop :=
  intMin ≤ value ∧ value ≤ intMax

instance (value : Int) : Decidable (InSignedInt value) :=
  inferInstanceAs (Decidable (intMin ≤ value ∧ value ≤ intMax))

/-- An integer representable as a binary64 number. For a nonzero integer, its
magnitude is a normalized significand times two to the unbiased exponent minus
52. Multiplying through by two to the 52nd keeps the equation in naturals.
The integer observation identifies the two floating-point zeros. -/
def NumberRepresents (value : Int) : Prop :=
  value = 0 ∨ ∃ exponent significand : Nat,
    exponent ≤ 1023 ∧ 2 ^ 52 ≤ significand ∧ significand < 2 ^ 53 ∧
      value.natAbs * 2 ^ 52 = significand * 2 ^ exponent

/-- The integer observation of round-to-nearest Number addition. Only its
exact-integer case is needed here. If the mathematical sum is representable,
it is the unique nearest value, so fractional candidates and tie-breaking have
no bearing on the result. -/
def NumberAdds (left right result : Int) : Prop :=
  NumberRepresents left ∧ NumberRepresents right ∧ NumberRepresents result ∧
    ∀ candidate, NumberRepresents candidate →
      (result - (left + right)).natAbs ≤ (candidate - (left + right)).natAbs

/-- Every signed 32-bit integer has a binary64 representation. -/
theorem number_represents_int {value : Int} (fits : InSignedInt value) : NumberRepresents value := by
  by_cases zero : value = 0
  · exact Or.inl zero
  have nonzero : value.natAbs ≠ 0 := by simpa using zero
  have small : value.natAbs < 2 ^ 32 := by
    unfold InSignedInt intMin intMax at fits
    omega
  let exponent := value.natAbs.log2
  have exponentSmall : exponent < 32 := (Nat.log2_lt nonzero).2 small
  obtain ⟨lower, upper⟩ := (Nat.log2_eq_iff nonzero).1 (show value.natAbs.log2 = exponent from rfl)
  have lowPower : exponent + (52 - exponent) = 52 := by omega
  have highPower : exponent + 1 + (52 - exponent) = 53 := by omega
  have lowerScaled := Nat.mul_le_mul_right (2 ^ (52 - exponent)) lower
  have upperScaled := Nat.mul_lt_mul_of_pos_right upper (Nat.pow_pos (by decide : 0 < 2))
    (k := 2 ^ (52 - exponent))
  rw [← Nat.pow_add, lowPower] at lowerScaled
  rw [← Nat.pow_add, highPower] at upperScaled
  refine Or.inr ⟨exponent, value.natAbs * 2 ^ (52 - exponent), by omega, lowerScaled, upperScaled, ?_⟩
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (52 - exponent), lowPower]

/-- A representable sum is the only nearest integer result. -/
theorem number_adds_iff {left right result : Int}
    (leftFits : InSignedInt left) (rightFits : InSignedInt right) (sumFits : InSignedInt (left + right)) :
    NumberAdds left right result ↔ result = left + right := by
  have sumRepresented := number_represents_int sumFits
  constructor
  · rintro ⟨_, _, _, nearest⟩
    have exactDistance := nearest (left + right) sumRepresented
    have zeroDistance : (result - (left + right)).natAbs = 0 := by simpa using exactDistance
    have exactSum : result - (left + right) = 0 := Int.natAbs_eq_zero.mp zeroDistance
    omega
  · rintro rfl
    exact ⟨number_represents_int leftFits, number_represents_int rightFits, sumRepresented,
      fun _ _ => by simp⟩

/-- For a primitive `int` addition, the generated Number operation and the IR
rule agree on each integer result under the same input and sum bounds. The
non-long selector is the IR's switch between primitive integer widths. -/
theorem primitive_add_preserved {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (narrow : p.isLong type = false) (leftFits : InSignedInt a) (rightFits : InSignedInt b)
    (sumFits : InSignedInt (a + b)) (leftValue : IR.EvalIR p env left (.number a))
    (rightValue : IR.EvalIR p env right (.number b)) :
    IR.EvalIR p env (.call type .plus .primitive left right) (.number result) ↔
      NumberAdds a b result := by
  have evaluated := IR.EvalIR.primitive (type := type) (op := .plus) leftValue rightValue rfl
  rw [narrow] at evaluated
  change IR.EvalIR p env (.call type .plus .primitive left right) (.number (a + b)) at evaluated
  rw [number_adds_iff leftFits rightFits sumFits]
  constructor
  · intro outcome
    exact Result.number.inj (IR.evalIR_det outcome evaluated)
  · rintro rfl
    exact evaluated

end Buttermilk.TypeScriptIntAddition
