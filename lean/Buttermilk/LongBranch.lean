import Buttermilk.IR

/-!
# Branch selection after a long comparison

TypeScript compares bigint operands in integer order. Go and Java compare
signed 64-bit words, which preserve that order for in-range inputs. The
comparison tag selects one IR arm, whose result is passed to the continuation.
-/

namespace Buttermilk

/-- The signed input range of a Buttermilk `long`. -/
def InSignedLong (value : Int) : Prop :=
  longMin ≤ value ∧ value ≤ longMax

instance (value : Int) : Decidable (InSignedLong value) :=
  inferInstanceAs (Decidable (longMin ≤ value ∧ value ≤ longMax))

private theorem int64_represents_long {value : Int} (fits : InSignedLong value) :
    (Int64.ofInt value).toInt = value := by
  unfold InSignedLong longMin longMax at fits
  apply Int64.toInt_ofInt_of_le <;> omega

/-- Go and Java's signed-word less-than agrees with TypeScript's bigint
less-than on signed 64-bit inputs. -/
theorem int64_less_agrees {a b : Int} (leftFits : InSignedLong a) (rightFits : InSignedLong b) :
    decide (Int64.ofInt a < Int64.ofInt b) = decide (a < b) := by
  simp [Int64.lt_iff_toInt_lt, int64_represents_long leftFits, int64_represents_long rightFits]

/-- When the target's less-than test agrees with integer ordering, the lowered
conditional evaluates exactly the arm chosen by the target's test and binds
its value for the remaining steps. Only the selected arm must evaluate. -/
theorem long_less_branch_preserved {p : IR.Program} {env : List (String × Result)}
    {left right returnValue : IR.Expr} {a b : Int} {test : Bool}
    {name type : String} {at_ : IR.At} {yes no : List IR.Step × IR.Expr}
    {steps : List IR.Step} {result : Result}
    (leftValue : IR.EvalIR p env left (.number a))
    (rightValue : IR.EvalIR p env right (.number b))
    (agrees : test = decide (a < b)) :
    IR.EvalBodyIR p env
        (.select name type at_ (.comparison .less left right) [("holds", yes), ("fails", no)] :: steps)
        returnValue result ↔
      ∃ value, IR.EvalBodyIR p env (if test then yes else no).1 (if test then yes else no).2 value ∧
        IR.EvalBodyIR p ((name, value) :: env) steps returnValue result := by
  let arm := (if test then "holds" else "fails", if test then yes else no)
  have subject : IR.EvalIR p env (.comparison .less left right) (.tag arm.1 []) := by
    simpa [arm, IR.conditionTag, Op.test, ← agrees] using
      (IR.EvalIR.comparison (operator := .less) leftValue rightValue)
  have found : [("holds", yes), ("fails", no)].find? (·.1 == arm.1) = some arm := by
    cases test <;> rfl
  constructor
  · intro outcome
    cases outcome with
    | select evaluated found' chosen continued =>
      have same := IR.evalIR_det subject evaluated
      injection same with sameTag
      rw [← sameTag, found] at found'
      cases found'
      exact ⟨_, chosen, continued⟩
  · rintro ⟨_, chosen, continued⟩
    exact .select subject found chosen continued

end Buttermilk
