import Buttermilk.Eval

/-! An unfinished fold may spend one cursor position to decrease a measure.
Finished states must stay finished for all remaining turns. -/

namespace Buttermilk

/-- A fold with enough positions finishes when every reachable turn preserves
its invariant and completes the work or spends one unit of the measure. -/
theorem SourceEvaluatesFor.exhaustsKeeping {file : File} {withMatch : Bool} {env : List (String × Result)}
    {item accumulator type : String} {body : ConditionalBranch Value}
    (work : Result → Nat) (valid finished : Result → Prop)
    (empty : ∀ state, valid state → work state = 0 → finished state)
    (turn : ∀ {value state next}, valid state →
      SourceEvaluatesBody file withMatch ((accumulator, state) :: (item, value) :: env)
        (body.steps.getD []) body.result type next →
      valid next ∧ (finished next ∨ (¬ finished state ∧ work next < work state)))
    {cursor : ForCursor} {state result : Result}
    (run : SourceEvaluatesFor file withMatch env item accumulator body type cursor state result)
    (initial : valid state)
    (enough : finished state ∨ work state ≤ cursor.remaining) : finished result := by
  suffices ∀ fuel, cursor.remaining ≤ fuel → finished result from this _ (Nat.le_refl _)
  intro fuel budget
  induction fuel generalizing cursor state with
  | zero =>
    cases run with
    | done exhausted =>
      rcases enough with finishedStart | fits
      · exact finishedStart
      · exact empty _ initial (by have := ForCursor.done_remaining exhausted; omega)
    | next advanced _ _ => have := ForCursor.advance_remaining advanced; omega
  | succ fuel ih =>
    cases run with
    | done exhausted =>
      rcases enough with finishedStart | fits
      · exact finishedStart
      · exact empty _ initial (by have := ForCursor.done_remaining exhausted; omega)
    | next advanced first rest =>
      have spent := ForCursor.advance_remaining advanced
      have ⟨nextValid, progress⟩ := turn initial first
      apply ih rest nextValid ?_ (by omega)
      rcases progress with completed | ⟨unfinished, decreased⟩
      · exact Or.inl completed
      · rcases enough with finishedStart | fits
        · exact (unfinished finishedStart).elim
        · exact Or.inr (by omega)

/-- Without a separate invariant, enough positions still imply exhaustion
when all turns finish or strictly decrease the work. -/
theorem SourceEvaluatesFor.exhausts {file : File} {withMatch : Bool} {env : List (String × Result)}
    {item accumulator type : String} {body : ConditionalBranch Value}
    (work : Result → Nat) (finished : Result → Prop)
    (empty : ∀ state, work state = 0 → finished state)
    (turn : ∀ {value state next},
      SourceEvaluatesBody file withMatch ((accumulator, state) :: (item, value) :: env)
        (body.steps.getD []) body.result type next →
      finished next ∨ (¬ finished state ∧ work next < work state))
    {cursor : ForCursor} {state result : Result}
    (run : SourceEvaluatesFor file withMatch env item accumulator body type cursor state result)
    (enough : finished state ∨ work state ≤ cursor.remaining) : finished result :=
  run.exhaustsKeeping work (fun _ => True) finished (fun state _ => empty state)
    (fun _ step => ⟨trivial, turn step⟩) trivial enough

end Buttermilk
