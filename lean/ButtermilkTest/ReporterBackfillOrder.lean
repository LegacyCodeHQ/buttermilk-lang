import ButtermilkTest.ReporterLiveLease
import Buttermilk.CallBound

/-! A rejected save ends the delivery. After a successful save, backfill
uses the returned lease and checkpoint. These proofs use the IR lowered
from Reporter's backfill fixture. -/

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

private def retrySave : Result := .tag "retrySave" []
private def stopped : Result := .tag "finished" [("disposition", retrySave)]

private def activeLease (lease : Result) : Result := .tag "active" [("lease", lease)]

private inductive SaveOutcome where
  | saved (updated : Result)
  | rejected

private def SaveOutcome.answer : SaveOutcome → Result
  | .saved updated => .tag "leaseSaved" [("updated", updated)]
  | .rejected => .tag "leaseRejected" []

private def SaveOutcome.state : SaveOutcome → Result
  | .saved updated => activeLease updated
  | .rejected => stopped

private def IsSave (call : Call) : Prop :=
  call.contract = "Backfill" ∧ call.operation = "saveCheckpoint"

private def SaveReply (answers : List Answer) (call : Call) (outcome : SaveOutcome) : Prop :=
  IsSave call ∧ ((answers.find? (·.call == call)).map (·.result)) = some outcome.answer

private def RejectedSave (answers : List Answer) (call : Call) : Prop :=
  SaveReply answers call .rejected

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
    (present : call ∈ calls) (save : IsSave call) : False := by
  unfold noSave at safe
  split at safe <;> try contradiction
  rename_i bound _
  have count := bound.property run
  simp only [beq_iff_eq] at safe
  have selected : call ∈ calls.filter (fun c => picksSave c.contract c.operation) :=
    List.mem_filter.mpr ⟨present, by simp [picksSave, save.1, save.2]⟩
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

private theorem saveStep {answers env item prior calls result call outcome}
    (run : RunsBodyIR program answers loopCode.2
      (("run", prior) :: ("attempt", item) :: env) loopCode.1 calls result)
    (present : call ∈ calls) (reply : SaveReply answers call outcome) :
    ∃ fetch, calls = [fetch, call] ∧ fetch.operation = "fetchCommitPage" ∧ result = outcome.state := by
  obtain ⟨arm, member, branch⟩ := selectReturns run
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact False.elim (noSave_sound (by decide) branch present reply.1)
  cases branch with
  | bind _ branch =>
    cases branch with
    | bind _ branch =>
      obtain ⟨arm, member, branch⟩ := selectReturns branch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact False.elim (noSave_sound (by decide) branch present reply.1)
      · exact False.elim (noSave_sound (by decide) branch present reply.1)
      cases branch with
      | ask _ _ branch =>
        rcases List.mem_cons.mp present with rfl | present
        · exact False.elim ((by decide : "fetchCommitPage" ≠ "saveCheckpoint") reply.1.2)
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
                  · have returned := reply.2
                    rw [answered] at returned
                    injection returned with got
                    simp only at got
                    subst_vars
                    have savedValue := localResult (by simp) saved (value := outcome.answer)
                    have dispositionValue := evalIR_det disposition (.tag .nil)
                    subst_vars
                    refine ⟨_, rfl, rfl, evalIR_det eval ?_⟩
                    apply evalExpr_sound program 16
                    cases outcome <;>
                      simp [evalExpr, evalArgsIR, evalFieldsIR, evalBodyIR, bindNames, program,
                        afterWrite, SaveOutcome.answer, SaveOutcome.state, activeLease,
                        retrySave, stopped, List.find?, List.lookup_cons]
                  · contradiction
        · exact False.elim (noSave_sound (by decide) branch present reply.1)
        · exact False.elim (noSave_sound (by decide) branch present reply.1)

private abbrev DeliveryFold (answers : List Answer) (env : Source.Env) :=
  RunsFoldIR program answers env "attempt" "run" loopCode.1 loopCode.2

private theorem quietFold {answers env cursor calls final state}
    (run : DeliveryFold answers env cursor state calls final)
    (keeps : ∀ {item calls result}, RunsBodyIR program answers loopCode.2
      (("run", state) :: ("attempt", item) :: env) loopCode.1 calls result →
      calls = [] ∧ result = state) :
    calls = [] ∧ final = state := by
  suffices ∀ limit, cursor.remaining ≤ limit → calls = [] ∧ final = state from this _ (Nat.le_refl _)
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
      obtain ⟨quiet, same⟩ := keeps step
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
        obtain ⟨fetch, calls, fetchOp, state⟩ := saveStep step present (outcome := .rejected) rejected
        subst_vars
        obtain ⟨quiet, final⟩ := quietFold rest stoppedStep
        subst_vars
        simp [EndsAtRejection, RejectedSave, SaveReply, IsSave, SaveOutcome.state, fetchOp]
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
    · exact False.elim (noSave_sound (by decide) tail afterLoop rejected.1)

private theorem selectKnown {p answers env binder type at_ subject arms calls result tag fields arm}
    (run : RunsBodyIR p answers (.ref .local binder type) env
      [.select binder type at_ subject arms] calls result)
    (value : EvalIR p env subject (.tag tag fields))
    (selected : arms.find? (·.1 == tag) = some arm) :
    RunsBodyIR p answers arm.2.2 env arm.2.1 calls result := by
  cases run with
  | select observed found branch tail =>
    have same := evalIR_det observed value
    cases same
    rw [selected] at found
    cases found
    obtain ⟨quiet, returned⟩ := returnBinding tail
    subst_vars
    simpa using branch

private abbrev CheckpointArm := String × (List IR.Step × Expr)

private def checkpointArms (outer : List IR.Step) : List CheckpointArm :=
  match outer with
  | [.select _ _ _ _ arms] =>
    match arms.lookup "active" with
    | some (.bind .. :: .bind .. :: [.select _ _ _ _ checkpoints], _) => checkpoints
    | _ => []
  | _ => []

private def readsCheckpoint (source : String) (leaseAt checkpointAt : At) (rest : List IR.Step) :
    List IR.Step :=
  .bind "lease" "Lease" leaseAt (.part (.ref .local source "PageRun") "lease" "Lease") ::
  .bind "checkpoint" "Checkpoint" checkpointAt
    (.part (.ref .local "lease" "Lease") "checkpoint" "Checkpoint") :: rest

private theorem afterCheckpoint {source leaseAt checkpointAt rest answers ret env calls result fields checkpoint}
    (state : env.lookup source = some (activeLease (.parts fields)))
    (saved : fields.lookup "checkpoint" = some checkpoint)
    (run : RunsBodyIR program answers ret env (readsCheckpoint source leaseAt checkpointAt rest) calls result) :
    RunsBodyIR program answers ret
      (("checkpoint", checkpoint) :: ("lease", .parts fields) :: env) rest calls result := by
  change RunsBodyIR _ _ _ _ (.bind .. :: .bind .. :: _) _ _ at run
  cases run with
  | bind gotLease run =>
    have same := evalIR_det gotLease
      (EvalIR.choicePart (tag := "active") (fields := [("lease", .parts fields)])
        (EvalIR.scoped (by decide) state) rfl)
    subst_vars
    cases run with
    | bind gotCheckpoint tail =>
      have same := evalIR_det gotCheckpoint (EvalIR.part (EvalIR.scoped (by decide) rfl) saved)
      subst_vars
      exact tail

private theorem loopCheckpoint {answers env item calls result fields tag parts arm}
    (run : RunsBodyIR program answers loopCode.2
      (("run", activeLease (.parts fields)) :: ("attempt", item) :: env) loopCode.1 calls result)
    (saved : fields.lookup "checkpoint" = some (.tag tag parts))
    (selected : (checkpointArms loopCode.1).find? (·.1 == tag) = some arm) :
    RunsBodyIR program answers arm.2.2
      (("checkpoint", .tag tag parts) :: ("lease", .parts fields) ::
        ("run", activeLease (.parts fields)) :: ("attempt", item) :: env) arm.2.1 calls result := by
  have active := selectKnown run
    (EvalIR.scoped (by decide) (by rfl) :
      EvalIR program _ (.ref .local "run" "PageRun") (activeLease (.parts fields))) (by rfl)
  have checkpoint := afterCheckpoint rfl saved active
  exact selectKnown checkpoint (EvalIR.scoped (by decide) rfl) selected

private theorem finalCheckpoint {answers env calls result fields tag parts arm}
    (run : RunsBodyIR program answers backfill.returnValue
      (("bmMatch17_", activeLease (.parts fields)) :: env) finishCode calls result)
    (saved : fields.lookup "checkpoint" = some (.tag tag parts))
    (selected : (checkpointArms (finishCode.drop 1)).find? (·.1 == tag) = some arm) :
    RunsBodyIR program answers arm.2.2
      (("checkpoint", .tag tag parts) :: ("lease", .parts fields) ::
        ("final", activeLease (.parts fields)) :: ("bmMatch17_", activeLease (.parts fields)) :: env)
      arm.2.1 calls result := by
  change RunsBodyIR _ _ _ _ (.bind .. :: _) _ _ at run
  cases run with
  | bind reads tail =>
    have same := localResult rfl reads (value := activeLease (.parts fields))
    subst_vars
    have active := selectKnown tail
      (EvalIR.scoped (by decide) (by rfl) :
        EvalIR program _ (.ref .local "final" "PageRun") (activeLease (.parts fields))) (by rfl)
    have checkpoint := afterCheckpoint rfl saved active
    exact selectKnown checkpoint (EvalIR.scoped (by decide) rfl) selected

private def fetchWith (lease page : Result) : Call :=
  ⟨"Backfill", "fetchCommitPage", [lease, page]⟩

private def publishWith (lease : Result) : Call :=
  ⟨"Backfill", "publishImport", [lease]⟩

private theorem pagingStep {answers env item calls result fields parts next}
    (run : RunsBodyIR program answers loopCode.2
      (("run", activeLease (.parts fields)) :: ("attempt", item) :: env) loopCode.1 calls result)
    (saved : fields.lookup "checkpoint" = some (.tag "paging" parts))
    (nextPage : parts.lookup "next" = some next) :
    ∃ rest, calls = fetchWith (.parts fields) next :: rest := by
  have paging := loopCheckpoint run saved (by rfl)
  cases paging with
  | ask arguments _ _ =>
    have actual := evalAllIR_det arguments
      (.cons (.scoped (by decide) rfl)
        (.cons (.choicePart (.scoped (by decide) rfl) nextPage) .nil))
    subst_vars
    exact ⟨_, rfl⟩

private theorem readyStep {answers env item calls result fields parts}
    (run : RunsBodyIR program answers loopCode.2
      (("run", activeLease (.parts fields)) :: ("attempt", item) :: env) loopCode.1 calls result)
    (saved : fields.lookup "checkpoint" = some (.tag "readyToPublish" parts)) :
    calls = [] ∧ result = activeLease (.parts fields) :=
  returnLocal rfl (loopCheckpoint run saved (by rfl))

private theorem pagingReturn {answers env calls result fields parts}
    (run : RunsBodyIR program answers backfill.returnValue
      (("bmMatch17_", activeLease (.parts fields)) :: env) finishCode calls result)
    (saved : fields.lookup "checkpoint" = some (.tag "paging" parts)) : calls = [] := by
  have paging := finalCheckpoint run saved (by rfl)
  cases paging
  rfl

private theorem readyReturn {answers env calls result fields parts}
    (run : RunsBodyIR program answers backfill.returnValue
      (("bmMatch17_", activeLease (.parts fields)) :: env) finishCode calls result)
    (saved : fields.lookup "checkpoint" = some (.tag "readyToPublish" parts)) :
    calls = [publishWith (.parts fields)] := by
  have ready := finalCheckpoint run saved (by rfl)
  cases ready with
  | ask arguments _ tail =>
    have actual := evalAllIR_det arguments (.cons (.scoped (by decide) rfl) .nil)
    subst_vars
    obtain ⟨arm, member, branch⟩ := selectReturns tail
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> cases branch <;> rfl

private inductive CheckpointIn : Result → Result → Prop where
  | fields : fields.lookup "checkpoint" = some checkpoint → CheckpointIn (.parts fields) checkpoint

private def UsesSavedLease (lease : Result) (later : List Call) : Prop :=
  (∀ parts next, CheckpointIn lease (.tag "paging" parts) → parts.lookup "next" = some next →
    later = [] ∨ later.head? = some (fetchWith lease next)) ∧
  (∀ parts, CheckpointIn lease (.tag "readyToPublish" parts) →
    later = [publishWith lease])

private theorem usesSavedLease_afterFold {answers env cursor lease calls final after result}
    (run : DeliveryFold answers env cursor (activeLease lease) calls final)
    (finish : RunsBodyIR program answers backfill.returnValue
      (("bmMatch17_", final) :: env) finishCode after result) :
    UsesSavedLease lease (calls ++ after) := by
  constructor
  · intro parts next checkpoint nextPage
    cases checkpoint with
    | fields saved =>
      cases run with
      | done _ => exact Or.inl (pagingReturn finish saved)
      | next _ step _ =>
        obtain ⟨rest, found⟩ := pagingStep step saved nextPage
        rw [found]
        exact Or.inr rfl
  · intro parts checkpoint
    cases checkpoint with
    | fields saved =>
      obtain ⟨quiet, same⟩ := quietFold run (fun step => readyStep step saved)
      subst_vars
      exact readyReturn finish saved

private def FollowsSaved (answers : List Answer) : List Call → Prop
  | [] => True
  | call :: rest =>
    (∀ lease, SaveReply answers call (.saved lease) → UsesSavedLease lease rest) ∧
    FollowsSaved answers rest

private theorem prependWithoutSave {answers} {first rest : List Call}
    (quiet : ∀ call ∈ first, ∀ lease, ¬SaveReply answers call (.saved lease))
    (tail : FollowsSaved answers rest) : FollowsSaved answers (first ++ rest) := by
  induction first with
  | nil => exact tail
  | cons call first ih =>
    constructor
    · intro lease saved
      exact False.elim (quiet call (by simp) lease saved)
    · exact ih (fun c mem => quiet c (by simp [mem]))

private theorem finishFollowsSaved {answers env calls result}
    (run : RunsBodyIR program answers backfill.returnValue env finishCode calls result) :
    FollowsSaved answers calls := by
  have quiet : ∀ call ∈ calls, ∀ lease, ¬SaveReply answers call (.saved lease) :=
    fun call present _ saved => noSave_sound (by decide) run present saved.1
  have tail : FollowsSaved answers [] := trivial
  simpa using prependWithoutSave quiet tail

private def hasSaved {answers ret env steps calls result}
    (_ : RunsBodyIR program answers ret env steps calls result) : Prop :=
  ∃ call ∈ calls, ∃ lease, SaveReply answers call (.saved lease)

private theorem sameSavedLease {answers call first second}
    (left : SaveReply answers call (.saved first)) (right : SaveReply answers call (.saved second)) :
    first = second := by
  have equal := left.2.symm.trans right.2
  simp [SaveOutcome.answer] at equal
  exact equal

private theorem foldFollowsSaved {answers env cursor initial calls final finishCalls result}
    (run : DeliveryFold answers env cursor initial calls final)
    (finish : RunsBodyIR program answers backfill.returnValue
      (("bmMatch17_", final) :: env) finishCode finishCalls result) :
    FollowsSaved answers (calls ++ finishCalls) := by
  suffices ∀ limit, cursor.remaining ≤ limit → FollowsSaved answers (calls ++ finishCalls) from
    this _ (Nat.le_refl _)
  intro limit fits
  induction limit generalizing cursor initial calls final with
  | zero =>
    cases run with
    | done _ => exact finishFollowsSaved finish
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    cases run with
    | done _ => exact finishFollowsSaved finish
    | next advanced step rest =>
      have smaller := ForCursor.advance_decreases advanced
      have suffix := ih rest finish (by omega)
      by_cases successful : hasSaved step
      · obtain ⟨call, present, lease, saved⟩ := successful
        obtain ⟨fetch, sequence, fetchOp, state⟩ := saveStep step present saved
        subst_vars
        simp only [List.cons_append, List.nil_append, FollowsSaved]
        refine ⟨?_, ?_, suffix⟩
        · intro _ reply
          exact False.elim ((by decide : "fetchCommitPage" ≠ "saveCheckpoint")
            (fetchOp.symm.trans reply.1.2))
        · intro updated reply
          have same := sameSavedLease saved reply
          cases same
          exact usesSavedLease_afterFold rest finish
      · simpa only [List.append_assoc] using
          prependWithoutSave (fun call present lease saved => successful ⟨call, present, lease, saved⟩) suffix

private theorem usesSavedLease_at {answers before call after lease}
    (follows : FollowsSaved answers (before ++ call :: after))
    (saved : SaveReply answers call (.saved lease)) : UsesSavedLease lease after := by
  induction before with
  | nil => exact follows.1 lease saved
  | cons _ before ih => exact ih follows.2

/-- For any completed delivery, a successful checkpoint save hands its
returned lease to the next fetch or publication. The remaining budget may
end a paging delivery immediately. A ready checkpoint makes one publication call. -/
theorem successfulSave_uses_updated_lease {answers args calls result before call after lease}
    (run : RunsBodyIR program answers backfill.returnValue
      (bindNames backfill.params args) backfill.steps calls result)
    (split : calls = before ++ call :: after) (saved : SaveReply answers call (.saved lease)) :
    UsesSavedLease lease after := by
  obtain ⟨_, remaining⟩ := runAfterBindings run
  change RunsBodyIR _ _ _ _ (.fold .. :: finishCode) _ _ at remaining
  cases remaining with
  | fold _ _ _ loop finish =>
    have follows := foldFollowsSaved loop finish
    rw [split] at follows
    exact usesSavedLease_at follows saved

end ButtermilkTest.ReporterBackfillOrder
