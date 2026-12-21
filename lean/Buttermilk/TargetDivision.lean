import Buttermilk.IntAddition
import Buttermilk.LongRepresentation

/-! A signed target word divides toward zero, wraps the quotient at its width,
and fails on zero. TypeScript's long uses exact BigInts before wrapping. -/

namespace Buttermilk

def wordDivide (wide : Bool) (a b : Int) : Option Int :=
  if b = 0 then none
  else if wide then some ((Int64.ofInt a / Int64.ofInt b).toInt)
  else some ((Int32.ofInt a / Int32.ofInt b).toInt)

def bigintDivide (a b : Int) : Option Int :=
  (integerQuotient a b).map (fun q => q.bmod (2 ^ 64))

/-- The IR succeeds exactly for a nonzero divisor and returns the signed quotient. -/
theorem IR.primitive_divide_iff {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (lhs : IR.EvalIR p env left (.number a)) (rhs : IR.EvalIR p env right (.number b)) :
    IR.EvalIR p env (.call type .divide .primitive left right) (.number result) ↔
      b ≠ 0 ∧ result = Op.divide.arithmetic (p.isLong type) a b := by
  constructor
  · intro execution
    cases execution with
    | primitive leftValue rightValue allowed =>
      have leftSame := Result.number.inj (IR.evalIR_det leftValue lhs)
      have rightSame := Result.number.inj (IR.evalIR_det rightValue rhs)
      simp [leftSame, rightSame] at allowed ⊢
      simpa [Op.canEvaluate] using allowed
  · rintro ⟨nonzero, rfl⟩
    exact .primitive lhs rhs (by simp [Op.canEvaluate, nonzero])

/-- Go, Java, and Rust's signed 32-bit division preserves the IR result. -/
theorem IR.primitive_divide_int32_preserved {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (narrow : p.isLong type = false) (leftFits : InSignedInt a) (rightFits : InSignedInt b)
    (lhs : IR.EvalIR p env left (.number a)) (rhs : IR.EvalIR p env right (.number b)) :
    IR.EvalIR p env (.call type .divide .primitive left right) (.number result) ↔
      wordDivide false a b = some result := by
  rw [IR.primitive_divide_iff lhs rhs, narrow]
  by_cases zero : b = 0
  · simp [wordDivide, zero]
  · simp [wordDivide, zero, Op.arithmetic, integerQuotient,
      int32_represents_int leftFits, int32_represents_int rightFits, eq_comm]

/-- Go, Java, and Rust's signed 64-bit division preserves the IR result. -/
theorem IR.primitive_divide_int64_preserved {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (wide : p.isLong type = true) (leftFits : InSignedLong a) (rightFits : InSignedLong b)
    (lhs : IR.EvalIR p env left (.number a)) (rhs : IR.EvalIR p env right (.number b)) :
    IR.EvalIR p env (.call type .divide .primitive left right) (.number result) ↔
      wordDivide true a b = some result := by
  rw [IR.primitive_divide_iff lhs rhs, wide]
  by_cases zero : b = 0
  · simp [wordDivide, zero]
  · simp [wordDivide, zero, Op.arithmetic, integerQuotient, wrapInteger,
      int64_represents_long leftFits, int64_represents_long rightFits, eq_comm]

/-- TypeScript's BigInt quotient followed by signed narrowing preserves the IR result. -/
theorem IR.primitive_divide_bigint_preserved {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b result : Int}
    (wide : p.isLong type = true)
    (lhs : IR.EvalIR p env left (.number a)) (rhs : IR.EvalIR p env right (.number b)) :
    IR.EvalIR p env (.call type .divide .primitive left right) (.number result) ↔
      bigintDivide a b = some result := by
  rw [IR.primitive_divide_iff lhs rhs, wide]
  by_cases zero : b = 0
  · simp [bigintDivide, integerQuotient, zero]
  · simp [bigintDivide, zero, Op.arithmetic, integerQuotient, wrapInteger, eq_comm]

end Buttermilk
