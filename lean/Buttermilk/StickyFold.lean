import Buttermilk.MatchRun

/-!
# A tag a fold keeps

A fold promises `result == T when start == T` (notebook: reference/verification,
A tag a fold keeps, K9). The check reads the loop body: every branch, through `if`
and `match`, returns the accumulator or `T`. Then a step that starts with `T`
ends with `T` (`keeps_run`), and so does the whole fold (`fold_keeps`), for any
number of items. `keeps_eval` and `evalFold_keeps` say the same of the evaluation the
checks reason about.
-/

namespace Buttermilk.Verification

open Buttermilk.Source

/-- How deeply `if` and `match` may nest in a loop body the check reads. -/
def keepsFuel : Nat := 32

/-- Every branch of `v` returns the accumulator `acc` or the tag `tag`, with no
steps of its own. -/
def keeps (acc tag : String) : Nat → Value → Bool
  | 0, _ => false
  | _ + 1, .path name [] => name.text == acc || name.text == tag
  | _ + 1, .tag name [] => name.text == tag
  | fuel + 1, .ifValue _ _ _ _ yes no _ =>
    (yes.steps.getD []).isEmpty && keeps acc tag fuel yes.result &&
      (no.steps.getD []).isEmpty && keeps acc tag fuel no.result
  | fuel + 1, .matchValue _ _ arms _ =>
    arms.all fun arm => (arm.steps.getD []).isEmpty && keeps acc tag fuel arm.result
  | _, _ => false

/-- Whether K9 accepts claim `c` of function `f`: `f` returns a fold that starts
from the parameter its guard names, and the loop body keeps the guarded tag. -/
def keptFold? (file : File) (f : FnDecl) (c : Claim) : Bool :=
  match f.returnValue, c.holds, c.given with
  | .forValue _ _ _ acc (.path start []) body _,
      .compare (.path res []) .eq (.path tag []),
      some (.compare (.path guarded []) .eq (.path tag' [])) =>
    !f.entry && f.steps.isEmpty && res.text == "result" &&
      guarded.text == start.text && tag'.text == tag.text &&
      tag.text != "result" && start.text != "result" &&
      !f.params.any (·.name.text == "result") &&
      !f.params.any (·.name.text == tag.text) &&
      (f.params.find? (·.name.text == start.text)).any (·.type.text == f.result.text) &&
      (choiceOf? file f.result.text tag.text).any (·.parts.isEmpty) &&
      (choiceOf? file f.result.text start.text).isNone &&
      (choiceOf? file f.result.text acc.text).isNone &&
      (body.steps.getD []).isEmpty && keeps acc.text tag.text keepsFuel body.result
  | _, _, _ => false

/-- A claim K9 speaks to: a function returning a fold, with a guarantee
`result == T when name == U`. -/
def keptFoldShape (f : FnDecl) (c : Claim) : Bool :=
  match f.returnValue, c.holds, c.given with
  | .forValue .., .compare (.path res []) .eq (.path _ []),
      some (.compare (.path _ []) .eq (.path _ [])) => res.text == "result"
  | _, _, _ => false

/-- A value that keeps the tag, read where the accumulator holds that tag, is
that tag. -/
theorem keeps_run {file : File} {answers : List Answer} {type acc tag : String}
    (accFree : choiceOf? file type acc = none) (tagChoice : (choiceOf? file type tag).isSome)
    : ∀ (fuel : Nat) {depth env v calls r}, keeps acc tag fuel v = true →
      env.lookup acc = some (.tag tag []) →
      RunValue file answers depth env v type calls r → r = .tag tag []
  | 0, _, _, _, _, _, k, _, _ => by simp [keeps] at k
  | fuel + 1, depth, env, v, calls, r, k, state, run => by
    cases v with
    | tag name fields =>
      cases fields with
      | cons => simp [keeps] at k
      | nil =>
        simp only [keeps, beq_iff_eq] at k
        cases run with
        | tag fs => cases fs; rw [k]
    | path head parts =>
      cases parts with
      | cons => simp [keeps] at k
      | nil =>
        simp only [keeps, Bool.or_eq_true, beq_iff_eq] at k
        cases run with
        | tagAlone found =>
          rcases k with k | k
          · rw [k] at found; simp [found] at accFree
          · rw [k]
        | path free read projected =>
          have noChoice := free rfl
          rcases k with k | k
          · cases read with
            | «local» found =>
              rw [k, state] at found
              simp only [Result.project, Option.some.injEq] at projected
              cases found; exact projected.symm
            | global missing _ _ => rw [k, state] at missing; contradiction
          · rw [k] at noChoice; simp [noChoice] at tagChoice
    | ifValue op left right operandType yes no position =>
      simp only [keeps, Bool.and_eq_true, List.isEmpty_iff] at k
      obtain ⟨⟨⟨yesSteps, yesKeeps⟩, noSteps⟩, noKeeps⟩ := k
      cases run with
      | ifValue _ _ branch =>
        split at branch
        · dsimp only at branch
          rw [yesSteps] at branch
          cases branch with
          | ret inner => exact keeps_run accFree tagChoice fuel yesKeeps state inner
        · dsimp only at branch
          rw [noSteps] at branch
          cases branch with
          | ret inner => exact keeps_run accFree tagChoice fuel noKeeps state inner
    | matchValue subject parts arms position =>
      simp only [keeps, List.all_eq_true, Bool.and_eq_true, List.isEmpty_iff] at k
      cases run with
      | matchValue _ found body =>
        obtain ⟨steps, armKeeps⟩ := k _ (List.mem_of_find?_eq_some found)
        rw [steps] at body
        cases body with
        | ret inner => exact keeps_run accFree tagChoice fuel armKeeps state inner
    | _ => simp [keeps] at k

/-- A fold whose body keeps the tag, and that starts with the tag, ends with it. -/
theorem fold_keeps {file : File} {answers : List Answer} {type acc tag item : String}
    {body : ConditionalBranch Value} {fuel : Nat}
    (accFree : choiceOf? file type acc = none) (tagChoice : (choiceOf? file type tag).isSome)
    (noSteps : body.steps.getD [] = []) (bodyKeeps : keeps acc tag fuel body.result = true)
    {depth env cursor state calls final}
    (run : RunFor file answers depth env item acc body type cursor state calls final)
    (start : state = .tag tag []) : final = .tag tag [] := by
  suffices ∀ limit, cursor.remaining ≤ limit → final = .tag tag [] from this _ (Nat.le_refl _)
  intro limit fits
  induction limit generalizing cursor state calls final with
  | zero =>
    cases run with
    | done _ => exact start
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    cases run with
    | done _ => exact start
    | next advanced first more =>
      have smaller := ForCursor.advance_decreases advanced
      rw [noSteps] at first
      cases first with
      | ret inner =>
        have kept := keeps_run accFree tagChoice fuel bodyKeeps (by simp [start]) inner
        exact ih more kept (by omega)

/-- A value that keeps the tag, evaluated where the accumulator holds that tag, is
that tag. -/
theorem keeps_eval {file : File} {type acc tag : String}
    (accFree : choiceOf? file type acc = none) (tagChoice : (choiceOf? file type tag).isSome)
    : ∀ (fuel : Nat) {env v r}, keeps acc tag fuel v = true →
      env.lookup acc = some (.tag tag []) →
      SourceEvaluates file true env v type r → r = .tag tag []
  | 0, _, _, _, k, _, _ => by simp [keeps] at k
  | fuel + 1, env, v, r, k, state, run => by
    cases v with
    | tag name fields =>
      cases fields with
      | cons => simp [keeps] at k
      | nil =>
        simp only [keeps, beq_iff_eq] at k
        cases run with
        | tag fs => cases fs; rw [k]
    | path head parts =>
      cases parts with
      | cons => simp [keeps] at k
      | nil =>
        simp only [keeps, Bool.or_eq_true, beq_iff_eq] at k
        cases run with
        | tagAlone found =>
          rcases k with k | k
          · rw [k] at found; simp [found] at accFree
          · rw [k]
        | param free found projected _ =>
          have noChoice := free rfl
          rcases k with k | k
          · rw [k, state] at found
            simp only [Result.project, Option.some.injEq] at projected
            cases found; exact projected.symm
          · rw [k] at noChoice; simp [noChoice] at tagChoice
        | value free missing _ _ _ _ =>
          have noChoice := free rfl
          rcases k with k | k
          · rw [k, state] at missing; contradiction
          · rw [k] at noChoice; simp [noChoice] at tagChoice
    | ifValue op left right operandType yes no position =>
      simp only [keeps, Bool.and_eq_true, List.isEmpty_iff] at k
      obtain ⟨⟨⟨yesSteps, yesKeeps⟩, noSteps⟩, noKeeps⟩ := k
      cases run with
      | ifValue _ _ _ branch =>
        split at branch
        · dsimp only at branch
          rw [yesSteps] at branch
          cases branch with
          | ret inner => exact keeps_eval accFree tagChoice fuel yesKeeps state inner
        · dsimp only at branch
          rw [noSteps] at branch
          cases branch with
          | ret inner => exact keeps_eval accFree tagChoice fuel noKeeps state inner
    | matchValue subject parts arms position =>
      simp only [keeps, List.all_eq_true, Bool.and_eq_true, List.isEmpty_iff] at k
      cases run with
      | matchLocal _ _ found body | matchGlobal _ _ _ _ found body =>
        obtain ⟨steps, armKeeps⟩ := k _ (List.mem_of_find?_eq_some found)
        rw [steps] at body
        cases body with
        | ret inner => exact keeps_eval accFree tagChoice fuel armKeeps state inner
    | _ => simp [keeps] at k

/-- A fold whose body keeps the tag, and that starts with the tag, ends with it, as the checks evaluate it. -/
theorem evalFold_keeps {file : File} {type acc tag item : String}
    {body : ConditionalBranch Value} {fuel : Nat}
    (accFree : choiceOf? file type acc = none) (tagChoice : (choiceOf? file type tag).isSome)
    (noSteps : body.steps.getD [] = []) (bodyKeeps : keeps acc tag fuel body.result = true)
    {env cursor state final}
    (run : SourceEvaluatesFor file true env item acc body type cursor state final)
    (start : state = .tag tag []) : final = .tag tag [] := by
  refine run.keeps (holds := (· = .tag tag [])) ?_ start
  intro value state next held turn
  rw [noSteps] at turn
  cases turn with
  | ret inner => exact keeps_eval accFree tagChoice fuel bodyKeeps (by simp [held]) inner

end Buttermilk.Verification
