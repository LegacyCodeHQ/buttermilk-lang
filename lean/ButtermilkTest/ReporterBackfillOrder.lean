import ButtermilkTest.ReporterLiveLease
import Buttermilk.CallBound

/-! A rejected checkpoint save is the final platform call of the delivery.
The proof uses the IR lowered from Reporter's backfill fixture. -/

namespace ButtermilkTest.ReporterBackfillOrder

open Buttermilk ButtermilkText IR

private def source : String := include_str "../../targets/conformance/Reporter/backfill_pages.bm"

private def parsed : IR.Program :=
  match parseProgram source with
  | .ok file => IR.lowerSource "backfill_pages.bm" file
  | .error _ =>
    { source := "backfill_pages.bm", types := [], operations := [], contracts := [],
      values := [], functions := [] }

private def functions : List IR.Function := parsed.functions

-- Unfold a closed IR function without repeatedly running the reader during proofs.
open Lean in
local elab "backfillFunction" name:str : term => do
  let fnType := mkConst ``IR.Function
  let fns ← unsafe Meta.evalExpr (List IR.Function)
    (mkApp (mkConst ``List [Level.zero]) fnType) (mkConst ``functions)
  let some f := fns.find? (·.name == name.getString) | throwError "missing backfill function"
  return toExpr f

private def backfill : IR.Function := backfillFunction "runBackfillPages"
private def afterWrite : IR.Function := backfillFunction "afterWrite"

private def program : IR.Program :=
  { parsed with functions := [afterWrite, backfill] }

#guard functions.map Lean.toExpr == program.functions.map Lean.toExpr

private def loopCode : List IR.Step × Expr :=
  match backfill.steps[7]? with
  | some (IR.Step.fold _ _ _ _ _ _ _ _ steps result) => (steps, result)
  | _ => ([], .number 0 "int")

private def rejected : Result := .tag "leaseRejected" []
private def retrySave : Result := .tag "retrySave" []
private def stopped : Result := .tag "finished" [("disposition", retrySave)]

private def RejectedSave (answers : List Answer) (call : Call) : Prop :=
  call.contract = "Backfill" ∧ call.operation = "saveCheckpoint" ∧
    ((answers.find? (·.call == call)).map (·.result)) = some rejected

private theorem localResult {p env name type value result}
    (valueAt : List.lookup name env = some value)
    (eval : EvalIR p env (.ref .local name type) result) : result = value :=
  evalIR_det eval (.scoped (by decide) valueAt)

private theorem returnLocal {p answers env name type calls result value}
    (lookup : List.lookup name env = some value)
    (run : RunsBodyIR p answers (.ref .local name type) env [] calls result) :
    calls = [] ∧ result = value := by
  cases run with
  | nil eval => exact ⟨rfl, localResult lookup eval⟩

private theorem returnBinding {p answers env name type value calls result}
    (run : RunsBodyIR p answers (.ref .local name type) ((name, value) :: env) [] calls result) :
    calls = [] ∧ result = value :=
  returnLocal (by simp) run

private theorem selectReturns {p answers env binder type at_ subject arms calls result}
    (run : RunsBodyIR p answers (.ref .local binder type) env
      [.select binder type at_ subject arms] calls result) :
    ∃ arm ∈ arms, RunsBodyIR p answers arm.2.2 env arm.2.1 calls result := by
  cases run with
  | select _ found branch tail =>
    obtain ⟨quiet, same⟩ := returnBinding tail
    subst_vars
    exact ⟨_, List.mem_of_find?_eq_some found, by simpa using branch⟩

private def picksSave : CallBound.Select := fun contract op =>
  contract == "Backfill" && op == "saveCheckpoint"

private def noSave (steps : List IR.Step) : Bool :=
  match CallBound.certify picksSave 64 steps with
  | .ok bound => bound.val == 0
  | .error _ => false

private theorem noSave_sound {steps p answers ret env calls result call}
    (safe : noSave steps = true) (run : RunsBodyIR p answers ret env steps calls result)
    (present : call ∈ calls) (rejected : RejectedSave answers call) : False := by
  unfold noSave at safe
  split at safe <;> try contradiction
  rename_i bound _
  have count := bound.property run
  simp only [beq_iff_eq] at safe
  have selected : call ∈ calls.filter (fun c => picksSave c.contract c.operation) :=
    List.mem_filter.mpr ⟨present, by simp [picksSave, rejected.1, rejected.2.1]⟩
  have nil : (calls.filter (fun c => picksSave c.contract c.operation)) = [] := by
    rw [CallBound.count, safe] at count
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)
  simp [nil] at selected

private theorem stoppedStep {answers env item calls result}
    (run : RunsBodyIR program answers loopCode.2
      (("run", stopped) :: ("attempt", item) :: env) loopCode.1 calls result) :
    calls = [] ∧ result = stopped := by
  change RunsBodyIR _ _ _ _ [.select ..] _ _ at run
  cases run with
  | select subject chosen body tail =>
    have observed := localResult (by simp) subject (value := stopped)
    cases observed
    change _ = some _ at chosen
    have expectedArm := Option.some.inj chosen
    subst_vars
    obtain ⟨quiet, same⟩ := returnBinding body
    subst_vars
    exact returnBinding tail

private theorem rejectedStep {answers env item prior calls result call}
    (run : RunsBodyIR program answers loopCode.2
      (("run", prior) :: ("attempt", item) :: env) loopCode.1 calls result)
    (present : call ∈ calls) (rejects : RejectedSave answers call) :
    ∃ fetch, calls = [fetch, call] ∧ fetch.operation = "fetchCommitPage" ∧ result = stopped := by
  obtain ⟨arm, member, branch⟩ := selectReturns run
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact False.elim (noSave_sound (by decide) branch present rejects)
  cases branch with
  | bind _ branch =>
    cases branch with
    | bind _ branch =>
      obtain ⟨arm, member, branch⟩ := selectReturns branch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact False.elim (noSave_sound (by decide) branch present rejects)
      · exact False.elim (noSave_sound (by decide) branch present rejects)
      cases branch with
      | ask _ _ branch =>
        rcases List.mem_cons.mp present with rfl | present
        · exact False.elim ((by decide : "fetchCommitPage" ≠ "saveCheckpoint") rejects.2.1)
        obtain ⟨arm, member, branch⟩ := selectReturns branch
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · cases branch with
          | ask _ answered tail =>
            cases tail with
            | bind saved tail =>
              cases tail with
              | bind disposition tail =>
                cases tail with
                | nil eval =>
                  rcases List.mem_cons.mp present with rfl | impossible
                  · have reply := rejects.2.2
                    rw [answered] at reply
                    injection reply with got
                    simp only at got
                    subst_vars
                    have savedValue := localResult (by simp) saved (value := rejected)
                    have dispositionValue := evalIR_det disposition (.tag .nil)
                    subst_vars
                    refine ⟨_, rfl, rfl, evalIR_det eval ?_⟩
                    apply evalExpr_sound program 16
                    simp [evalExpr, evalArgsIR, evalFieldsIR, evalBodyIR, bindNames, program,
                      afterWrite, rejected, retrySave, stopped, List.find?, List.lookup_cons]
                  · contradiction
        · exact False.elim (noSave_sound (by decide) branch present rejects)
        · exact False.elim (noSave_sound (by decide) branch present rejects)

private abbrev DeliveryFold (answers : List Answer) (env : Source.Env) :=
  RunsFoldIR program answers env "attempt" "run" loopCode.1 loopCode.2

private theorem stoppedFold {answers env cursor calls final}
    (run : DeliveryFold answers env cursor stopped calls final) :
    calls = [] ∧ final = stopped := by
  suffices ∀ limit, cursor.remaining ≤ limit → calls = [] ∧ final = stopped from this _ (Nat.le_refl _)
  intro limit fits
  induction limit generalizing cursor calls final with
  | zero =>
    cases run with
    | done _ => exact ⟨rfl, rfl⟩
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    cases run with
    | done _ => exact ⟨rfl, rfl⟩
    | next advanced step rest =>
      obtain ⟨quiet, state⟩ := stoppedStep step
      subst_vars
      have smaller := ForCursor.advance_decreases advanced
      obtain ⟨quiet, final⟩ := ih rest (by omega)
      simpa using And.intro quiet final

private def EndsAtRejection (answers : List Answer) (final : Result) : List Call → Prop
  | [] => True
  | call :: rest =>
    (RejectedSave answers call → rest = [] ∧ final = stopped) ∧ EndsAtRejection answers final rest

private theorem prependSafe {answers final} {first rest : List Call}
    (quiet : ∀ call ∈ first, ¬RejectedSave answers call)
    (tail : EndsAtRejection answers final rest) : EndsAtRejection answers final (first ++ rest) := by
  induction first with
  | nil => exact tail
  | cons call first ih =>
    constructor
    · intro rejected
      exact False.elim (quiet call (by simp) rejected)
    · exact ih (fun c mem => quiet c (by simp [mem]))

private def hasRejected {answers ret env steps calls result}
    (_ : RunsBodyIR program answers ret env steps calls result) : Prop :=
  ∃ call ∈ calls, RejectedSave answers call

private theorem foldEnds {answers env cursor initial calls final}
    (run : DeliveryFold answers env cursor initial calls final) :
    EndsAtRejection answers final calls := by
  suffices ∀ limit, cursor.remaining ≤ limit → EndsAtRejection answers final calls from this _ (Nat.le_refl _)
  intro limit fits
  induction limit generalizing cursor initial calls final with
  | zero =>
    cases run with
    | done _ => trivial
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    cases run with
    | done _ => trivial
    | next advanced step rest =>
      by_cases firstRejects : hasRejected step
      · obtain ⟨call, present, rejected⟩ := firstRejects
        obtain ⟨fetch, calls, fetchOp, state⟩ := rejectedStep step present rejected
        subst_vars
        obtain ⟨quiet, final⟩ := stoppedFold rest
        subst_vars
        simp [EndsAtRejection, RejectedSave, fetchOp]
      · have smaller := ForCursor.advance_decreases advanced
        exact prependSafe (fun call present rejected => firstRejects ⟨call, present, rejected⟩)
          (ih rest (by omega))

private theorem ends_after {answers final before call after}
    (safe : EndsAtRejection answers final (before ++ call :: after))
    (rejected : RejectedSave answers call) : after = [] ∧ final = stopped := by
  induction before with
  | nil => exact safe.1 rejected
  | cons _ before ih => exact ih safe.2

private def finishCode : List IR.Step := backfill.steps.drop 8

private theorem stoppedReturn {answers env calls result}
    (run : RunsBodyIR program answers backfill.returnValue
      (("bmMatch17_", stopped) :: env) finishCode calls result) :
    calls = [] ∧ result = retrySave := by
  change RunsBodyIR _ _ _ _ (.bind .. :: _) _ _ at run
  cases run with
  | bind reads run =>
    have same := localResult (by simp) reads (value := stopped)
    subst_vars
    cases run with
    | select subject chosen step tail =>
      have same := localResult (by simp) subject (value := stopped)
      cases same
      have arm := Option.some.inj chosen
      subst_vars
      cases step with
      | nil value =>
        have projected := evalIR_det value
          (EvalIR.choicePart (tag := "finished") (fields := [("disposition", retrySave)])
            (EvalIR.scoped (by decide) (by rfl)) (by rfl))
        subst_vars
        exact returnBinding tail

private def afterBindings : List IR.Step → List IR.Step
  | .bind .. :: rest => afterBindings rest
  | rest => rest

private theorem runAfterBindings {p answers ret calls result} :
    ∀ {steps env}, RunsBodyIR p answers ret env steps calls result →
      ∃ later, RunsBodyIR p answers ret later (afterBindings steps) calls result
  | .bind .. :: remaining, _, .bind _ tail => runAfterBindings (steps := remaining) tail
  | [], env, run => ⟨env, run⟩
  | .call .. :: _, env, run => ⟨env, run⟩
  | .ask .. :: _, env, run => ⟨env, run⟩
  | .select .. :: _, env, run => ⟨env, run⟩
  | .fold .. :: _, env, run => ⟨env, run⟩
termination_by steps _ _ => steps.length

private theorem memberOfAppend {first second before after : List Call} {call : Call}
    (split : first ++ second = before ++ call :: after) : call ∈ first ∨ call ∈ second :=
  List.mem_append.mp (by rw [split]; simp)

 /-- Any completed delivery with a rejected checkpoint save ends its trace at
that save and returns `retrySave`, for any budget and platform replies. -/
theorem rejectedSave_ends_delivery {answers args calls result before call after}
    (run : RunsBodyIR program answers backfill.returnValue
      (bindNames backfill.params args) backfill.steps calls result)
    (split : calls = before ++ call :: after) (rejected : RejectedSave answers call) :
    after = [] ∧ result = retrySave := by
  obtain ⟨_, remaining⟩ := runAfterBindings run
  change RunsBodyIR _ _ _ _ (.fold .. :: finishCode) _ _ at remaining
  cases remaining with
  | fold _ _ _ loop tail =>
    rcases memberOfAppend split with inLoop | afterLoop
    · have safe := foldEnds loop
      obtain ⟨earlier, later, decomposition⟩ := List.append_of_mem inLoop
      have halt := (ends_after (decomposition ▸ safe) rejected).2
      rw [halt] at tail
      obtain ⟨quiet, returned⟩ := stoppedReturn tail
      rw [quiet, List.append_nil] at split
      rw [split] at safe
      exact ⟨(ends_after safe rejected).1, returned⟩
    · exact False.elim (noSave_sound (by decide) tail afterLoop rejected)

end ButtermilkTest.ReporterBackfillOrder
