import Buttermilk.IR

/-!
# Primitive integer addition

Go's int32 and Java's int add as signed 32-bit words. When the operands and
their sum fit in signed 32 bits, encoding preserves both operands and decoding
the target sum gives the integer result computed by the IR.
-/

namespace Buttermilk

/-- The portable `int` range. -/
def InSignedInt (value : Int) : Prop :=
  intMin ≤ value ∧ value ≤ intMax

instance (value : Int) : Decidable (InSignedInt value) :=
  inferInstanceAs (Decidable (intMin ≤ value ∧ value ≤ intMax))

/-- IR primitive addition on the non-long path computes the mathematical sum. -/
theorem IR.primitive_narrow_add_iff {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (narrow : p.isLong type = false) (leftValue : IR.EvalIR p env left (.number a))
    (rightValue : IR.EvalIR p env right (.number b)) :
    IR.EvalIR p env (.call type .plus .primitive left right) (.number result) ↔ result = a + b := by
  have evaluated := IR.EvalIR.primitive (type := type) (op := .plus) leftValue rightValue rfl
  rw [narrow] at evaluated
  change IR.EvalIR p env (.call type .plus .primitive left right) (.number (a + b)) at evaluated
  constructor
  · intro outcome
    exact Result.number.inj (IR.evalIR_det outcome evaluated)
  · rintro rfl
    exact evaluated

/-- The integer observation of signed 32-bit addition used by Go and Java. -/
def int32Add (left right : Int) : Int :=
  (Int32.ofInt left + Int32.ofInt right).toInt

/-- A signed 32-bit input survives conversion to a target word and back. -/
theorem int32_represents_int {value : Int} (fits : InSignedInt value) :
    (Int32.ofInt value).toInt = value := by
  unfold InSignedInt intMin intMax at fits
  apply Int32.toInt_ofInt_of_le <;> omega

/-- A sum in the signed 32-bit range survives word addition unchanged. -/
theorem int32_add_exact {left right : Int} (fits : InSignedInt (left + right)) :
    int32Add left right = left + right := by
  unfold int32Add
  rw [← Int32.ofInt_add]
  exact int32_represents_int fits

/-- Go and Java's word model preserves both operands and agrees with the IR on
the result of an in-range primitive `int` addition. -/
theorem primitive_int32_add_preserved {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (narrow : p.isLong type = false) (leftFits : InSignedInt a) (rightFits : InSignedInt b)
    (sumFits : InSignedInt (a + b)) (leftValue : IR.EvalIR p env left (.number a))
    (rightValue : IR.EvalIR p env right (.number b)) :
    (Int32.ofInt a).toInt = a ∧ (Int32.ofInt b).toInt = b ∧
      (IR.EvalIR p env (.call type .plus .primitive left right) (.number result) ↔
        result = int32Add a b) := by
  refine ⟨int32_represents_int leftFits, int32_represents_int rightFits, ?_⟩
  rw [int32_add_exact sumFits]
  exact IR.primitive_narrow_add_iff narrow leftValue rightValue

end Buttermilk
