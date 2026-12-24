import Buttermilk.KeyedErasure
import Buttermilk.CompatibilityScan

/-! A recognized lookup returns the hit tag exactly when a row has the searched key. -/

namespace Buttermilk.KeyedPresence

open Verification (projectNames)
open CompatibilityScan (namedTag list_no_choice)
open KeyedErasure (keyMatches)

structure Plan extends KeyedErasure.Plan where
  hit : String
  miss : String

private def turnChecks (file : File) (type : String) (item acc : Name)
    (p : Plan) (body : ConditionalBranch Value) : Bool :=
  match body.result with
  | .ifValue op (.path row [field]) (.path needle []) operandType yes no _ =>
    match yes.result, no.result with
    | .path found [], .path kept [] =>
      op.op == .equal && row.text == item.text && field.text == p.field.text &&
      needle.text == p.needle.text && found.text == p.hit && kept.text == acc.text &&
      (body.steps.getD []).isEmpty && (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty &&
      (choiceOf? file operandType needle.text).isNone &&
      (choiceOf? file type acc.text).isNone && namedTag file type p.hit
    | _, _ => false
  | _ => false

private theorem turn_sound {file : File} {item acc : Name} {type : String}
    {p : Plan} {body : ConditionalBranch Value} {env : List (String × Result)}
    {row needle state r : Result}
    (nsd : NoStoredDefinedOps file)
    (rowBound : env.lookup item.text = some row)
    (accBound : env.lookup acc.text = some state)
    (needleBound : env.lookup p.needle.text = some needle)
    (checked : turnChecks file type item acc p body = true)
    (run : SourceEvaluatesBody file true env (body.steps.getD []) body.result type r) :
    r = (if keyMatches p.field needle row then .tag p.hit [] else state) := by
  unfold turnChecks at checked
  split at checked
  next op rowName field needleName operandType yes no position bodyResult =>
    split at checked
    next found kept yesResult noResult =>
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at checked
      obtain ⟨opEq, rowEq, fieldEq, needleEq, hitEq, keepEq, steps, yesSteps, noSteps,
        noNeedleTag, noAccTag, hitTag⟩ := checked
      rw [steps, bodyResult] at run
      cases run with
      | ret ev =>
        cases ev with
        | ifValue _ lhs rhs branch =>
          have projected {compared : Result}
              (ev : SourceEvaluates file true env (.path rowName [field]) operandType compared) :
              row.project [field] = some compared := by
            cases ev with
            | param _ found projected _ =>
              rw [rowEq, rowBound] at found
              cases found
              exact projected
            | value _ missing _ _ _ _ => rw [rowEq, rowBound] at missing; contradiction
          have key := projected lhs
          have value := KeyedUniqueness.boundPath noNeedleTag (needleEq.symm ▸ needleBound) rhs
          rw [projectNames (b := [p.field]) (by simp [fieldEq])] at key
          simp only [keyMatches, key, Option.any_some]
          simp only [opEq, value] at branch
          split
          next same =>
            simp only [same, ite_true, yesSteps, yesResult] at branch
            obtain ⟨decl, named⟩ := CompatibilityScan.namedTag_sound hitTag
            have ev : SourceEvaluates file true env (.path found []) type (.tag p.hit []) :=
              by simpa [hitEq] using (SourceEvaluates.tagAlone (tag := found) (hitEq.symm ▸ named) : SourceEvaluates file true env (.path found []) type (.tag found.text []))
            cases branch with
            | ret actual => exact evaluates_deterministic nsd actual ev
          next different =>
            simp only [different, Bool.false_eq_true, ↓reduceIte, noSteps, noResult] at branch
            cases branch with
            | ret ev => exact KeyedUniqueness.boundPath (keepEq.symm ▸ noAccTag) (keepEq.symm ▸ accBound) ev
    next => contradiction
  next => contradiction

private theorem fold_sound {file : File} {item acc : Name} {type : String}
    {p : Plan} {body : ConditionalBranch Value} {env : List (String × Result)} {needle : Result}
    {rows : List Result} {state r : Result}
    (nsd : NoStoredDefinedOps file)
    (different : item.text ≠ acc.text)
    (needleItem : p.needle.text ≠ item.text)
    (needleAcc : p.needle.text ≠ acc.text)
    (needleBound : env.lookup p.needle.text = some needle)
    (checked : turnChecks file type item acc p body = true)
    (run : SourceEvaluatesFor file true env item.text acc.text body type (.items rows) state r) :
    r = (if rows.any (keyMatches p.field needle) then .tag p.hit [] else state) := by
  induction rows generalizing state r with
  | nil =>
    cases run with
    | done => simp
    | next advance => simp [ForCursor.advance] at advance
  | cons row rest ih =>
    cases run with
    | done advance => simp [ForCursor.advance] at advance
    | next advance turn tail =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
      obtain ⟨rfl, rfl⟩ := advance
      have eq := turn_sound (row := row) (state := state) (needle := needle) nsd
        (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different])
        (by simp)
        (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr needleItem,
          beq_eq_false_iff_ne.mpr needleAcc, needleBound]) checked turn
      rw [eq] at tail
      rw [ih tail]
      by_cases found : keyMatches p.field needle row = true
      · by_cases later : rest.any (keyMatches p.field needle) = true <;> simp [found, later]
      · simp [found]

def checks (file : File) (f : FnDecl) (p : Plan) : Bool :=
  match f.steps, f.returnValue with
  | [], .forValue item (.path input []) listType acc (.path initial []) body _ =>
    (file.listItem? listType).isSome &&
      input.text == p.input.text && initial.text == p.miss &&
      namedTag file f.result.text p.miss && p.hit != p.miss &&
      item.text != acc.text && p.needle.text != item.text && p.needle.text != acc.text &&
      turnChecks file f.result.text item acc p body
  | _, _ => false

theorem checks_sound {file : File} {f : FnDecl} {p : Plan} {env : List (String × Result)}
    {rows : List Result} {needle r : Result}
    (nsd : NoStoredDefinedOps file)
    (checked : checks file f p = true)
    (input : env.lookup p.input.text = some (.list rows))
    (key : env.lookup p.needle.text = some needle)
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    r = .tag (if rows.any (keyMatches p.field needle) then p.hit else p.miss) [] := by
  unfold checks at checked
  split at checked
  next item inputName listType acc initial body position steps value =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne] at checked
    obtain ⟨listed, sameInput, missEq, missTag, _, different, needleItem, needleAcc, turn⟩ := checked
    obtain ⟨itemType, listed⟩ := Option.isSome_iff_exists.mp listed
    obtain ⟨decl, missDecl⟩ := CompatibilityScan.namedTag_sound missTag
    rw [steps, value] at run
    cases run with
    | ret ev =>
      cases ev with
      | forValue _ collection cursor seed folded =>
        have known := KeyedUniqueness.boundPath (list_no_choice listed _) (sameInput.symm ▸ input) collection
        cases known
        simp [ForCursor.ofResult] at cursor
        subst cursor
        have init : SourceEvaluates file true env (.path initial []) f.result.text (.tag initial.text []) :=
          .tagAlone (missEq.symm ▸ missDecl)
        have seedEq := evaluates_deterministic nsd seed init
        rw [seedEq, missEq] at folded
        have result := fold_sound nsd different needleItem needleAcc key turn folded
        split <;> simp_all
  next => contradiction

end Buttermilk.KeyedPresence
