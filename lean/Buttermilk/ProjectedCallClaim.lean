import Buttermilk.GuardedReturnReplay

/-! A returned field and a guarantee can read the same pure call through
different names for the same values. -/

namespace Buttermilk.Verification.ProjectedCallClaim

open RelationalGuards (Path pathOf)
open RankedRecordDrain (Env reads readArgs readArgs_sound)
open ProjectedValue (site copiedPath)

private def locals : List Step → List String
  | .bind name _ _ :: rest => name.text :: locals rest
  | _ => []

private theorem paramsBound {file : File} {args : List Result} {params : List ParamDecl}
    (shapes : ShapeArgs file args params) {root : String} (member : root ∈ params.map (·.name.text)) :
    ((bindParams params args).lookup root).isSome = true := by
  induction shapes with
  | nil => simp at member
  | @cons x args param params shaped rest ih =>
    simp only [List.map_cons, List.mem_cons] at member
    by_cases eq : root = param.name.text
    · simp [eq, bindParams]
    · simpa [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using
        ih (member.resolve_left eq)

private theorem peel {file : File} {type : String} {value : Value} {out : Result}
    {keep : List String} : ∀ {steps env},
    RankedRecordDrain.preservedRoots keep steps = true →
    SourceEvaluatesBody file true env steps value type out →
    ∃ localEnv, (∀ root ∈ keep, localEnv.lookup root = env.lookup root) ∧
      (∀ root, (env.lookup root).isSome = true ∨ root ∈ locals steps →
        (localEnv.lookup root).isSome = true) ∧
      SourceEvaluates file true localEnv value type out := by
  intro steps
  induction steps with
  | nil =>
    intro env _ run
    cases run with
    | ret returned => exact ⟨env, by simp, by simp [locals], returned⟩
  | cons step rest ih =>
    intro env checked run
    cases run with
    | bind bound remaining =>
      rename_i name ty v r
      simp only [RankedRecordDrain.preservedRoots, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at checked
      obtain ⟨localEnv, kept, visible, returned⟩ := ih checked.2 remaining
      refine ⟨localEnv, ?_, ?_, returned⟩
      · intro root member
        have apart : root ≠ name.text := fun eq => checked.1 (eq ▸ member)
        simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using kept root member
      · intro root present
        apply visible
        simp only [locals, List.mem_cons, ← or_assoc] at present
        rcases present with (prior | rfl) | localRoot
        · left
          by_cases eq : root = name.text
          · simp [eq]
          · simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using prior
        · exact Or.inl (by simp)
        · exact Or.inr localRoot

private def projectArg (file : File) (f : FnDecl) (arg : Path) : Option Path :=
  if arg.root == "result" then copiedPath file f.result.text f.returnValue arg.names
  else if f.params.any (·.name.text == arg.root) then some arg
  else none

private def checks (file : File) (f : FnDecl) (field : List Name) (helper : Name) (args : List Value) : Bool :=
  (site file field f.result.text f.returnValue).any fun target =>
    match target.remaining, target.value with
    | [], .call callee actual =>
      callee.text == helper.text &&
      RankedRecordDrain.preservedRoots (f.params.map (·.name.text)) f.steps &&
      (file.fnNamed? helper.text).any fun called =>
        (args.mapM pathOf).any fun paths =>
          (paths.mapM (projectArg file f)).any fun projected =>
            projected.all (fun p => (f.params.map (·.name.text) ++ locals f.steps).contains p.root) &&
            readArgs file (called.params.map (·.type.text)) args paths &&
            readArgs file (called.params.map (·.type.text)) actual projected
    | _, _ => false

private def provesProjection (file : File) (f : FnDecl) (c : Claim) : Bool :=
  match c.each, c.given, c.holds with
  | none, none, .compare (.path result field) .eq (.call helper args) =>
    result.text == "result" && checks file f field helper args
  | _, _, _ => false


private theorem readsAgreed {file : File} {f : FnDecl} {out : Result} {env actual : Env}
    (kept : ∀ root ∈ f.params.map (·.name.text), actual.lookup root = env.lookup root)
    (inputs : ∀ root ∈ f.params.map (·.name.text), (env.lookup root).isSome = true)
    (returned : SourceEvaluates file true actual f.returnValue f.result.text out) :
    ∀ {paths projected : List Path}, paths.mapM (projectArg file f) = some projected →
    (∀ p ∈ projected, (actual.lookup p.root).isSome = true) →
    (∀ p ∈ paths, ((("result", out) :: env).lookup p.root).isSome = true) ∧
      reads paths (("result", out) :: env) = reads projected actual := by
  intro paths
  induction paths with
  | nil =>
    intro projected traced _
    cases traced
    exact ⟨by simp, rfl⟩
  | cons path paths ih =>
    intro projected traced bound
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at traced
    obtain ⟨head, tracedHead, tail, tracedTail, equal⟩ := traced
    cases equal
    obtain ⟨tailBound, tailRead⟩ := ih tracedTail (fun p m => bound p (List.mem_cons_of_mem _ m))
    have headRead : ((("result", out) :: env).lookup path.root).isSome = true ∧
        path.read (("result", out) :: env) = head.read actual := by
      unfold projectArg at tracedHead
      split at tracedHead
      · rename_i resultRoot
        have projected := ProjectedValue.copiedPath_sound tracedHead (bound head (by simp)) returned
        refine ⟨by simp [beq_iff_eq.mp resultRoot], ?_⟩
        simpa [Path.read, beq_iff_eq.mp resultRoot] using projected
      · rename_i apart
        split at tracedHead
        · rename_i inputRoot
          cases tracedHead
          obtain ⟨p, present, same⟩ := List.any_eq_true.mp inputRoot
          have member : path.root ∈ f.params.map (·.name.text) :=
            List.mem_map.mpr ⟨p, present, beq_iff_eq.mp same⟩
          simp [Path.read, List.lookup_cons, apart, kept path.root member, inputs path.root member]
        · contradiction
    refine ⟨?_, by simp [reads, headRead.2, tailRead]⟩
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact headRead.1
    · exact tailBound p m

private theorem readCall {file : File} {helper : Name} {callee : FnDecl}
    {values : List Value} {paths : List Path} {env : Env} {type : String} {out : Result}
    (named : file.fnNamed? helper.text = some callee)
    (args : readArgs file (callee.params.map (·.type.text)) values paths = true)
    (bound : ∀ p ∈ paths, (env.lookup p.root).isSome = true)
    (run : SourceEvaluates file true env (.call helper values) type out) :
    ∃ supplied, reads paths env = some supplied ∧
      SourceEvaluatesBody file true (bindParams callee.params supplied)
        callee.steps callee.returnValue callee.result.text out := by
  cases run with
  | call found evaluated body =>
    rw [named] at found
    cases found
    exact ⟨_, readArgs_sound args bound evaluated, body⟩

set_option maxHeartbeats 400000 in
private theorem projection_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {out : Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params)
    (checked : provesProjection file f c = true)
    (known : (conditionValue file (("result", out) :: bindParams f.params args) c.holds).isSome = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args)
      f.steps f.returnValue f.result.text out) :
    c.each = none ∧ expressionTrue file (("result", out) :: bindParams f.params args) c = true := by
  unfold provesProjection at checked
  split at checked
  next result field helper raw each given holds =>
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨root, proof⟩ := checked
    obtain ⟨target, located, valid⟩ := (Option.any_eq_true ..).mp proof
    split at valid
    next called actual empty atCall =>
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at valid
      obtain ⟨sameHelper, keep, selected⟩ := valid
      obtain ⟨callee, named, paramsChecked⟩ := (Option.any_eq_true ..).mp selected
      obtain ⟨paths, _, resolved⟩ := (Option.any_eq_true ..).mp paramsChecked
      obtain ⟨projected, traced, readsChecked⟩ := (Option.any_eq_true ..).mp resolved
      simp only [Bool.and_eq_true, and_assoc] at readsChecked
      obtain ⟨validRoots, claimArgs, localArgs⟩ := readsChecked
      obtain ⟨localEnv, stable, bound, evaluated⟩ := peel keep run
      obtain ⟨fieldValue, evaluatedField, readField⟩ := ProjectedValue.site_sound located evaluated
      have readReturned : out.project field = some fieldValue := by
        simpa [empty, Result.project] using readField
      have projectedBound (p : Path) (member : p ∈ projected) :
          (localEnv.lookup p.root).isSome = true := by
        apply bound p.root
        have validRoot := List.all_eq_true.mp validRoots p member
        simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_append] at validRoot
        exact validRoot.imp (paramsBound shapes) id
      obtain ⟨claimBound, sameArgs⟩ := readsAgreed stable
        (fun _ member => paramsBound shapes member) evaluated traced projectedBound
      rw [atCall] at evaluatedField
      obtain ⟨localValues, readLocal, localRun⟩ := readCall (sameHelper.symm ▸ named)
        localArgs projectedBound evaluatedField
      let env := ("result", out) :: bindParams f.params args
      have left : claimValue file env (.path result field) = some (ClaimValue.ofResult fieldValue) := by
        simp [claimValue, env, root, readReturned]
      change (conditionValue file env c.holds).isSome = true at known
      rw [holds] at known
      refine ⟨each, ?_⟩
      change expressionTrue file env c = true
      cases answer : evalSourceValue file true claimFuel env (.call helper raw) "" with
      | none =>
        have absent : claimValue file env (.call helper raw) = none := by simp [claimValue, answer]
        simp [conditionValue, left, absent] at known
      | some value =>
        obtain ⟨claimValues, readClaim, claimRun⟩ := readCall named claimArgs claimBound
          (evalSourceValue_sound file true claimFuel env _ _ _ answer)
        rw [sameArgs, readLocal, Option.some.injEq] at readClaim
        rw [← readClaim] at claimRun
        have eq := body_deterministic nsd claimRun localRun
        have right : claimValue file env (.call helper raw) = some (ClaimValue.ofResult fieldValue) := by
          simp [claimValue, answer, eq]
        simp [expressionTrue, given, holds, conditionValue, left, right]
        cases fieldValue <;> simp [ClaimValue.ofResult, compareClaim]
    next => contradiction
  next => contradiction

def proves (file : File) (f : FnDecl) (c : Claim) : Bool :=
  provesProjection file f c || GuardedReturnReplay.proves file f c

def Answers (file : File) (f : FnDecl) (c : Claim) (args : List Result) (result : Result) : Prop :=
  proves file f c = true →
    (conditionValue file (("result", result) :: bindParams f.params args) c.holds).isSome = true

theorem proves_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {out : Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params)
    (checked : proves file f c = true) (answered : Answers file f c args out)
    (run : SourceEvaluatesBody file true (bindParams f.params args)
      f.steps f.returnValue f.result.text out) :
    c.each = none ∧ expressionTrue file (("result", out) :: bindParams f.params args) c = true := by
  have known := answered checked
  rcases Bool.or_eq_true_iff.mp checked with projection | replay
  · exact projection_sound nsd shapes projection known run
  · exact GuardedReturnReplay.proves_sound nsd shapes replay known run

end Buttermilk.Verification.ProjectedCallClaim
