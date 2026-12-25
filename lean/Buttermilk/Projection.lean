import Buttermilk.IR

namespace Buttermilk.IR

/-- Every successful lowered projection comes from an actual base value
with that path, including through record fields, choice parts and lists. -/
theorem lowerParts_reflects {file : File} {p : Program} {env : List (String × Result)}
    {e : Expr} {ty : String} {parts : List Name} {r : Result}
    (run : EvalIR p env (lowerParts file e ty parts) r) :
    ∃ base, EvalIR p env e base ∧ base.project parts = some r := by
  induction parts generalizing e ty with
  | nil => exact ⟨_, run, rfl⟩
  | cons part rest ih =>
    rw [lowerParts] at run
    obtain ⟨_, next, tail⟩ := ih run
    cases next with
    | part base found | choicePart base found =>
      exact ⟨_, base, by simpa [Result.project, found] using tail⟩
    | count counted base => exact ⟨_, base, by simpa [Result.project, counted] using tail⟩
    | first name base =>
      have same := beq_iff_eq.mp name
      exact ⟨_, base, by simpa [Result.project, same, isCountPart] using tail⟩

/-- Once the base evaluates, lowering neither loses nor invents a field value. -/
theorem lowerParts_iff (file : File) (parts : List Name) (ty : String)
    {p : Program} {env : List (String × Result)} {e : Expr} {base r : Result}
    (evaluated : EvalIR p env e base) :
    EvalIR p env (lowerParts file e ty parts) r ↔ base.project parts = some r := by
  constructor
  · intro run
    obtain ⟨other, actual, projected⟩ := lowerParts_reflects run
    rw [evalIR_det evaluated actual]
    exact projected
  · exact lowerParts_eval file p env parts e ty base r evaluated

end Buttermilk.IR
