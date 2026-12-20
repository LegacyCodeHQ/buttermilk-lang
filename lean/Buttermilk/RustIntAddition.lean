import Buttermilk.IntAddition

/-!
# Rust primitive integer addition

The emitted expression is `Meters(self.0.wrapping_add(right.0))`. Rust documents
`i32::wrapping_add` as addition that wraps around at the boundary of the type:
the result is the one signed 32-bit value that differs from the mathematical
sum by a multiple of 2^32. On every pair of operands this is the word addition
the Go and Java proofs use, so the targets wrap alike on overflow. When both
operands and their sum fit in signed 32 bits, it is the IR's integer result.
-/

namespace Buttermilk.RustIntAddition

/-- The integer observation of `i32::wrapping_add`: `result` is a signed 32-bit
value and differs from the mathematical sum by a multiple of 2^32. -/
def WrappingAdds (left right result : Int) : Prop :=
  InSignedInt result ∧ (result - (left + right)) % 4294967296 = 0

/-- Rust's wrapping addition and Go's and Java's word addition give the same
result on every pair of operands, overflowing or not. -/
theorem rust_wrapping_add_iff {left right result : Int} :
    WrappingAdds left right result ↔ result = int32Add left right := by
  have word : int32Add left right = (left + right).bmod 4294967296 := by
    unfold int32Add
    rw [← Int32.ofInt_add, Int32.toInt_ofInt]
  rw [word]
  unfold WrappingAdds InSignedInt intMin intMax
  dsimp only [Int.bmod]
  constructor
  · rintro ⟨⟨_, _⟩, _⟩
    split <;> omega
  · rintro rfl
    split <;> omega

/-- A sum in the signed 32-bit range is the only wrapping result. -/
theorem wrapping_adds_exact {left right result : Int} (fits : InSignedInt (left + right)) :
    WrappingAdds left right result ↔ result = left + right := by
  rw [rust_wrapping_add_iff, int32_add_exact fits]

/-- For a primitive `int` addition, the generated `wrapping_add` and the IR rule
agree on each integer result when both operands and their sum fit in signed
32 bits. The non-long selector is the IR's switch between primitive integer
widths. -/
theorem primitive_rust_add_preserved {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (narrow : p.isLong type = false) (_leftFits : InSignedInt a) (_rightFits : InSignedInt b)
    (sumFits : InSignedInt (a + b)) (leftValue : IR.EvalIR p env left (.number a))
    (rightValue : IR.EvalIR p env right (.number b)) :
    IR.EvalIR p env (.call type .plus .primitive left right) (.number result) ↔
      WrappingAdds a b result := by
  rw [wrapping_adds_exact sumFits]
  exact IR.primitive_narrow_add_iff narrow leftValue rightValue

end Buttermilk.RustIntAddition
