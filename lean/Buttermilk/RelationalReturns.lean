import Buttermilk.OrderingClaim

/-! A numeric return can use the same local ordering facts as a call. -/
namespace Buttermilk.Verification.RelationalReturns

open RelationalGuards (Path)

open RelationalOffsets

private def orderFor (comparison : Comparison) (shift : Int) : Option Comparison :=
  if shift == 0 then some comparison else
  match comparison with
  | .le => if shift > 0 then some .le else if shift == -1 then some .lt else none
  | .lt => if shift > 0 then some .le else none
  | .ge => if shift < 0 then some .ge else if shift == 1 then some .gt else none
  | .gt => if shift < 0 then some .ge else none
  | _ => none

private theorem orderFor_sound {cmp order : Comparison} {shift x y : Int}
    (selected : orderFor cmp shift = some order) (ordered : Relations.compare order x y = true) :
    Relations.compare cmp x (y + shift) = true := by
  unfold orderFor at selected
  split at selected
  · rename_i zero
    simp only [beq_iff_eq] at zero
    cases selected
    simpa [zero] using ordered
  · cases cmp <;> simp only [] at selected <;> repeat' split at selected <;> try contradiction
    all_goals
      cases selected <;> simp_all [Relations.compare, RelationalGuards.compare, beq_iff_eq] <;> omega

private def rangeOrder (comparison : Comparison) (bounds : Bounds) : Option Comparison :=
  match comparison with
  | .lt | .le => orderFor comparison bounds.lo
  | .gt | .ge => orderFor comparison bounds.hi
  | .eq | .ne => if bounds.lo == bounds.hi then orderFor comparison bounds.lo else none

private theorem rangeOrder_sound {cmp order : Comparison} {b : Bounds} {x y shift : Int}
    (selected : rangeOrder cmp b = some order) (ordered : Relations.compare order x y = true)
    (lo : b.lo ≤ shift) (hi : shift ≤ b.hi) :
    Relations.compare cmp x (y + shift) = true := by
  cases cmp <;> simp only [rangeOrder] at selected
  case gt => have h := orderFor_sound selected ordered; simp [Relations.compare, RelationalGuards.compare] at h ⊢; omega
  case ge => have h := orderFor_sound selected ordered; simp [Relations.compare, RelationalGuards.compare] at h ⊢; omega
  case lt => have h := orderFor_sound selected ordered; simp [Relations.compare, RelationalGuards.compare] at h ⊢; omega
  case le => have h := orderFor_sound selected ordered; simp [Relations.compare, RelationalGuards.compare] at h ⊢; omega
  all_goals
    split at selected <;> try contradiction
    rename_i singleton
    have eq : b.lo = shift := by simp only [beq_iff_eq] at singleton; omega
    simpa [eq] using orderFor_sound selected ordered

structure Goal where
  subject : Name
  right : Name
  parts : List Name
  offset : Offset
  comparison : Comparison

def Goal.target (goal : Goal) : Path :=
  ⟨goal.right.text, goal.parts.map Name.text⟩

private def clauseFor (claim : Claim) : Option (Name × Comparison × Value) :=
  match claim.given, claim.holds with
  | none, .compare (.path subject []) op rhs => some (subject, op, rhs)
  | _, _ => none

def goalFor (file : File) (f : FnDecl) (claim : Claim) : Option Goal := do
  let (subject, op, rhs) ← clauseFor claim
  let (right, parts, offset) ← splitRight rhs
  guard (subject.text == "result" && right.text != "result" &&
    (OrderingClaim.inputType file f.params right parts).any (intBacked file) && intBacked file f.result.text)
  return ⟨subject, right, parts, offset, op⟩

theorem goalFor_details {file : File} {f : FnDecl} {c : Claim} {goal : Goal}
    (selected : goalFor file f c = some goal) :
    c.given = none ∧ c.holds = .compare (.path goal.subject []) goal.comparison
      (goal.offset.apply (.path goal.right goal.parts)) ∧
      goal.subject.text = "result" ∧ goal.right.text ≠ "result" ∧
      (OrderingClaim.inputType file f.params goal.right goal.parts).any (intBacked file) = true ∧
      (∀ sub op value, goal.offset = .term sub op value →
        (op.op = .minus ∧ sub = true) ∨ (op.op = .plus ∧ sub = false)) := by
  unfold goalFor at selected
  simp only [Option.bind_eq_bind, Option.pure_def] at selected
  obtain ⟨⟨subject, op, rhs⟩, clause, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨⟨right, parts, offset⟩, parsed, selected⟩ := Option.bind_eq_some_iff.mp selected
  simp only [guard] at selected
  split at selected <;> try contradiction
  rename_i eligible
  simp only [Option.pure_def, Option.bind_some] at selected
  cases selected
  obtain ⟨rhsShape, arithmetic⟩ := splitRight_details parsed
  have written : c.given = none ∧ c.holds = .compare (.path subject []) op rhs := by
    unfold clauseFor at clause
    split at clause <;> try contradiction
    rename_i given shape
    cases clause
    exact ⟨given, shape⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at eligible
  exact ⟨written.1, written.2.trans (congrArg _ rhsShape), eligible.1.1.1, eligible.1.1.2,
    eligible.1.2, arithmetic⟩

structure Context where
  scope : Scope
  records : RecordScope
  assumptions : List Predicate

def inputs (file : File) (f : FnDecl) : Context :=
  ⟨contractScope file f, { paramRecords file f with guards := parameterGuards f.params }, f.relations⟩

def Context.refine (ctx : Context) (file : File) (ty : String) (op : Op) (taken : Bool)
    (left right : Value) : Context :=
  { ctx with
    scope := refineBranch file ctx.scope ty op taken left right
    records := refineRecordBranch file ctx.records ty op taken left right }

def Context.bind (ctx : Context) (file : File) (facts : BindingFacts)
    (n t : Name) (v : Value) : Context :=
  ⟨bindLocal file ctx.scope n t v, bindWalkRecord file ctx.scope ctx.records n t v,
    facts ctx.scope ctx.records ctx.assumptions n v ++ forgetSumName n.text ctx.assumptions⟩

/-- A name a loop gives a new value each turn, of which nothing is known. -/
def Context.bindUnknown (ctx : Context) (name type : String) : Context :=
  ⟨(name, none) :: ctx.scope, Verification.bindUnknown ctx.records name type, forgetSumName name ctx.assumptions⟩

private def reflexive : Comparison → Bool
  | .le | .ge | .eq => true
  | _ => false

private def provesPath (file : File) (goal : Goal) (ty : String) (ctx : Context)
    (name : Name) (parts : List Name) : Bool :=
  let state := Relations.withAssumptions ctx.records.relations ctx.assumptions
  let left : Path := ⟨name.text, parts.map Name.text⟩
  (choiceOf? file ty name.text).isNone &&
    ((RelationalGuards.canonical state left == RelationalGuards.canonical state goal.target &&
        reflexive goal.comparison) ||
      RelationalGuards.proves state left goal.target goal.comparison)

private def returned (goal : Goal) : Name :=
  ⟨goal.right.text ++ "#return", goal.subject.position⟩

private def provesCall (file : File) (facts : BindingFacts) (goal : Goal) (ty : String)
    (ctx : Context) (v : Value) : Bool :=
  let n := returned goal
  provesPath file goal ty (ctx.bind file facts n ⟨ty, n.position⟩ v) n []

private def isBranch : Value → Bool
  | .ifValue .. | .matchValue .. | .forValue .. => true
  | _ => false

private def resultComparison (goal : Goal) (name : Name) : Predicate :=
  { subject := name, parameter := some goal.right, field := goal.parts.head?, fieldTail := goal.parts.drop 1
    comparison := goal.comparison, literal := "0", position := goal.subject.position }

private def Context.recordResult (ctx : Context) (goal : Goal) (name : Name) (proved : Bool) : Context :=
  if proved then { ctx with assumptions := resultComparison goal name :: ctx.assumptions } else ctx

private def Goal.orderAt (goal : Goal) (ctx : Context) : Option Comparison :=
  (goal.offset.bounds ctx.scope).bind (rangeOrder goal.comparison)

private def gapQuery (cmp : Comparison) (bounds : Bounds) : Option (Bool × Int) :=
  match cmp with
  | .le => some (false, -bounds.lo)
  | .lt => some (false, 1 - bounds.lo)
  | .ge => some (true, bounds.hi)
  | .gt => some (true, bounds.hi + 1)
  | _ => none

private def Goal.gapAt (goal : Goal) (ctx : Context) : Option (Bool × Int) :=
  (goal.offset.bounds ctx.scope).bind (gapQuery goal.comparison)

private def provesGapPath (file : File) (goal : Goal) (ty : String) (ctx : Context)
    (name : Name) (parts : List Name) (reverse : Bool) (gap : Int) : Bool :=
  let state := ctx.records.relations
  let edges := Relations.gaps state ctx.assumptions
  let left := RelationalGuards.canonical state ⟨name.text, parts.map Name.text⟩
  let right := RelationalGuards.canonical state goal.target
  (choiceOf? file ty name.text).isNone &&
    if reverse then RelationalGaps.witnessed edges right left gap else RelationalGaps.witnessed edges left right gap

private def provesGapCall (file : File) (facts : BindingFacts) (goal : Goal) (ty : String)
    (ctx : Context) (v : Value) (reverse : Bool) (gap : Int) : Bool :=
  let n := returned goal
  provesGapPath file goal ty (ctx.bind file facts n ⟨ty, n.position⟩ v) n [] reverse gap

private def Goal.unshifted (goal : Goal) (order : Comparison) : Goal :=
  { goal with offset := .none, comparison := order }

private def check (file : File) (facts : BindingFacts) (goal : Goal) (ty : String) :
    Nat → Context → List Step → Value → Bool
  | fuel + 1, ctx, .bind n t v :: rest, ret =>
    n.text != goal.right.text && goal.offset.preserves n.text &&
      let next := ctx.bind file facts n t v
      let next := match goal.orderAt ctx with
        | some order =>
          let base := goal.unshifted order
          next.recordResult base n (isBranch v && check file facts base t.text fuel ctx [] v)
        | none => next
      check file facts goal ty fuel next rest ret
  | _ + 1, ctx, [], .path name parts =>
    ((goal.orderAt ctx).any fun order => provesPath file { goal with comparison := order } ty ctx name parts) ||
    ((goal.gapAt ctx).any fun (reverse, gap) => provesGapPath file goal ty ctx name parts reverse gap)
  | fuel + 1, ctx, [], .ifValue op left right operandType yes no _ =>
    check file facts goal ty fuel (ctx.refine file operandType op.op true left right) (yes.steps.getD []) yes.result &&
    check file facts goal ty fuel (ctx.refine file operandType op.op false left right) (no.steps.getD []) no.result
  | fuel + 1, ctx, [], .matchValue _ _ arms _ =>
    arms.all fun arm => check file facts goal ty fuel ctx (arm.steps.getD []) arm.result
  -- A fold keeps the comparison when its start has it, and each turn's result has it
  -- where the turn's start does (notebook: reference/verification, A comparison a fold keeps).
  | fuel + 1, ctx, [], .forValue item _ collectionType acc initial body _ =>
    match goal.orderAt ctx with
    | some order =>
      let base := goal.unshifted order
      let turn := (ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown acc.text ty
      item.text != goal.right.text && acc.text != goal.right.text &&
        check file facts base ty fuel ctx [] initial &&
        check file facts base ty fuel (turn.recordResult base acc true) (body.steps.getD []) body.result
    | none => false
  | _ + 1, ctx, [], v@(.call ..) | _ + 1, ctx, [], v@(.method ..) =>
    ((goal.orderAt ctx).any fun order => provesCall file facts { goal with comparison := order } ty ctx v) ||
    ((goal.gapAt ctx).any fun (reverse, gap) => provesGapCall file facts goal ty ctx v reverse gap)
  | _, _, _, _ => false

mutual
private def valueDepth : Value → Nat
  | .ifValue _ _ _ _ ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    1 + max (stepsDepth (yesSteps.getD []) + valueDepth yes) (stepsDepth (noSteps.getD []) + valueDepth no)
  | .matchValue _ _ arms _ => 1 + armsDepth arms
  | .forValue _ _ _ _ initial ⟨steps, result⟩ _ =>
    1 + max (valueDepth initial) (stepsDepth (steps.getD []) + valueDepth result)
  | _ => 1
termination_by v => sizeOf v
decreasing_by
  all_goals
    simp_wf
    first | omega | have smaller := defaultStepsSize steps; omega
                  | have smaller := defaultStepsSize yesSteps; omega
                  | have smaller := defaultStepsSize noSteps; omega

private def armsDepth : List (MatchArm Value) → Nat
  | [] => 0
  | ⟨_, steps, v⟩ :: rest => max (stepsDepth (steps.getD []) + valueDepth v) (armsDepth rest)
termination_by arms => sizeOf arms
decreasing_by
  all_goals
    simp_wf
    first | omega | have smaller := defaultStepsSize steps; omega

private def stepsDepth : List Step → Nat
  | [] => 0
  | .bind _ _ v :: rest => 1 + valueDepth v + stepsDepth rest
  | _ :: rest => 1 + stepsDepth rest
termination_by steps => sizeOf steps
end

def provesBody (file : File) (facts : BindingFacts) (goal : Goal) (ty : String)
    (ctx : Context) (ret : Value) (steps : List Step) : Bool :=
  check file facts goal ty (stepsDepth steps + valueDepth ret) ctx steps ret

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    provesBody file (Relations.bindingFacts file claims) goal f.result.text (inputs file f) f.returnValue f.steps

def AssumptionsHold (assumptions : List Predicate) (env : Env) : Prop :=
  ∀ c ∈ assumptions, c.parameter.isSome → Relations.holds env c = true

structure Context.Models (ctx : Context) (env : Env) : Prop where
  scalar : Verification.Models ctx.scope env
  records : RecordModels ctx.records env
  guards : GuardModels ctx.records.guards env
  relations : RelationalGuards.Models ctx.records.relations env
  assumptions : AssumptionsHold ctx.assumptions env

/-- The modular premise for consuming a helper contract: each comparison
transferred by a binding holds of its evaluated result. -/
def BindingModels (file : File) (facts : BindingFacts) : Prop :=
  ∀ {ctx : Context} {env : Env} {n t : Name} {v : Value} {r : Result}, Context.Models ctx env →
    SourceEvaluates file true env v t.text r →
    AssumptionsHold (facts ctx.scope ctx.records ctx.assumptions n v) ((n.text, r) :: env)

theorem Context.Models.refine {file : File} {ctx : Context} {env : Env} {ty : String}
    {op : Op} {taken : Bool} {left right : Value} {a b : Result}
    (models : ctx.Models env)
    (first : SourceEvaluates file true env left ty a)
    (second : SourceEvaluates file true env right ty b)
    (decision : op.test a b = taken) :
    (ctx.refine file ty op taken left right).Models env :=
  ⟨refineBranch_sound models.scalar first second decision,
   refineRecordBranch_sound models.records models.guards first second decision,
   models.guards, RelationalGuards.refine_sound models.relations models.guards first second decision,
   models.assumptions⟩

theorem Context.Models.bind {file : File} {facts : BindingFacts} {ctx : Context} {env : Env}
    {n t : Name} {v : Value} {r : Result}
    (models : ctx.Models env) (helpers : BindingModels file facts)
    (ev : SourceEvaluates file true env v t.text r) :
    (ctx.bind file facts n t v).Models ((n.text, r) :: env) := by
  refine ⟨bindLocal_sound models.scalar ev, bindWalkRecord_sound models.scalar models.records models.guards ev,
    ?_, ?_, ?_⟩
  · unfold Context.bind bindWalkRecord
    split <;> exact models.guards.bind _ _ _
  · unfold Context.bind bindWalkRecord
    split <;> exact RelationalGuards.bindAlias_sound models.relations models.guards ev
  ·
    intro c member named
    rcases List.mem_append.mp member with added | prior
    · exact helpers models ev c added named
    · exact Relations.forgetAssumptions_sound models.assumptions c prior named

theorem Context.Models.bindUnknown {ctx : Context} {env : Env} {name type : String} {r : Result}
    (models : ctx.Models env) : (ctx.bindUnknown name type).Models ((name, r) :: env) := by
  refine ⟨?_, ?_, models.guards.bind _ _ _, RelationalGuards.forget_sound models.relations,
    Relations.forgetAssumptions_sound models.assumptions⟩
  · intro n
    by_cases same : n = name
    · simp [Context.bindUnknown, List.lookup_cons, same]
    · simpa [Context.bindUnknown, List.lookup_cons, beq_eq_false_iff_ne.mpr same] using models.scalar n
  · exact RecordModels.bind (fields := fun _ => .unknown) (paths := fun _ => .unknown) (facts := fun _ => none)
      (literals := fun _ => none) models.records (by simp) (by simp)

private theorem provesPath_read {file : File} {goal : Goal} {ty : String} {ctx : Context}
    {env : Env} {name : Name} {parts : List Name} {y : Int}
    (models : ctx.Models env) (right : goal.target.read env = some (.number y))
    (checked : provesPath file goal ty ctx name parts = true) :
    choiceOf? file ty name.text = none ∧
      ∃ x, (Path.mk name.text (parts.map Name.text)).read env = some (.number x) ∧
        Relations.compare goal.comparison x y = true := by
  unfold provesPath at checked
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at checked
  obtain ⟨noChoice, proved⟩ := checked
  have state := Relations.withAssumptions_sound models.relations models.assumptions
  refine ⟨noChoice, ?_⟩
  rcases proved with ⟨same, reflexivity⟩ | related
  · have left : (Path.mk name.text (parts.map Name.text)).read env = some (.number y) := by
      rw [← RelationalGuards.canonical_read state.2 _, same, RelationalGuards.canonical_read state.2 _, right]
    exact ⟨y, left, by revert reflexivity; cases goal.comparison <;>
      simp [reflexive, Relations.compare, RelationalGuards.compare]⟩
  · obtain ⟨x, y', readLeft, readRight, comparison⟩ := RelationalGuards.proves_sound state related
    rw [right] at readRight
    cases readRight
    exact ⟨x, readLeft, comparison⟩

private theorem target_bind {goal : Goal} {n : Name} {env : Env} {r : Result} {y : Int}
    (different : n.text ≠ goal.right.text) (right : goal.target.read env = some (.number y)) :
    goal.target.read ((n.text, r) :: env) = some (.number y) := by
  have neq := beq_eq_false_iff_ne.mpr (Ne.symm different)
  simpa [Goal.target, RelationalGuards.Path.read, List.lookup_cons, neq] using right

private theorem Context.Models.recordResult {goal : Goal} {ctx : Context} {env : Env}
    {n : Name} {r : Result} {y : Int} {proved : Bool}
    (models : ctx.Models ((n.text, r) :: env))
    (different : n.text ≠ goal.right.text) (right : goal.target.read env = some (.number y))
    (holds : proved = true → ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true) :
    (ctx.recordResult goal n proved).Models ((n.text, r) :: env) := by
  cases proved
  · exact models
  · refine ⟨models.scalar, models.records, models.guards, models.relations, ?_⟩
    intro c member named
    rcases List.mem_cons.mp member with same | old
    · subst c
      obtain ⟨x, rfl, cmp⟩ := holds rfl
      have different' := beq_eq_false_iff_ne.mpr (Ne.symm different)
      have parts : goal.parts.head?.toList ++ goal.parts.tail = goal.parts := by cases goal.parts <;> simp
      cases lookup : env.lookup goal.right.text with
      | none => simp [RelationalGuards.Path.read, Goal.target, lookup] at right
      | some root =>
        simp only [RelationalGuards.Path.read, Goal.target, lookup, Option.bind_some] at right
        have read : root.project goal.parts = some (.number y) :=
          (projectNames (b := goal.parts) (by simp [RelationalGuards.Path.names, Function.comp_def])).symm.trans right
        simpa [Relations.holds, resultComparison, parts, List.lookup_cons, different', lookup, read] using cmp
    · exact models.assumptions c old named

private theorem provesCall_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {ctx : Context} {env : Env} {v : Value} {r : Result} {y : Int}
    (helpers : BindingModels file facts) (models : ctx.Models env)
    (right : goal.target.read env = some (.number y))
    (checked : provesCall file facts goal ty ctx v = true)
    (ev : SourceEvaluates file true env v ty r) :
    ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true := by
  have distinct : (returned goal).text ≠ goal.right.text := by
    intro same
    have lengths := congrArg String.length same
    simp [returned] at lengths
  obtain ⟨_, x, found, cmp⟩ := provesPath_read (models.bind helpers ev) (target_bind distinct right) checked
  exact ⟨x, by simpa [RelationalGuards.Path.read, RelationalGuards.Path.names, Result.project] using found, cmp⟩

private theorem Goal.orderAt_sound {goal : Goal} {ctx : Context} {env : Env} {order : Comparison}
    (models : ctx.Models env) (selected : goal.orderAt ctx = some order) :
    ∃ shift, goal.offset.read env = some shift ∧
      ∀ x y, Relations.compare order x y = true → Relations.compare goal.comparison x (y + shift) = true := by
  obtain ⟨bounds, bounded, ordered⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨shift, read, lo, hi⟩ := Offset.bounds_sound models.scalar bounded
  exact ⟨shift, read, fun _ _ cmp => rangeOrder_sound ordered cmp lo hi⟩

private theorem Goal.gapAt_sound {goal : Goal} {ctx : Context} {env : Env} {reverse : Bool} {gap : Int}
    (models : ctx.Models env) (selected : goal.gapAt ctx = some (reverse, gap)) :
    ∃ shift, goal.offset.read env = some shift ∧
      ∀ x y : Int, (if reverse then y + gap ≤ x else x + gap ≤ y) →
        Relations.compare goal.comparison x (y + shift) = true := by
  obtain ⟨bounds, bounded, used⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨shift, read, lo, hi⟩ := Offset.bounds_sound models.scalar bounded
  refine ⟨shift, read, ?_⟩
  intro x y compared
  cases cmp : goal.comparison <;> simp [gapQuery, cmp] at used
  all_goals
    obtain ⟨rfl, rfl⟩ := used
    simp [RelationalGuards.compare, Relations.compare] at compared ⊢
    omega

private theorem provesGapPath_read {file : File} {goal : Goal} {ty : String} {ctx : Context}
    {env : Env} {name : Name} {parts : List Name} {y : Int} {reverse : Bool} {gap : Int}
    (models : ctx.Models env) (right : goal.target.read env = some (.number y))
    (checked : provesGapPath file goal ty ctx name parts reverse gap = true) :
    choiceOf? file ty name.text = none ∧
      ∃ x, (Path.mk name.text (parts.map Name.text)).read env = some (.number x) ∧
        (if reverse then y + gap ≤ x else x + gap ≤ y) := by
  unfold provesGapPath at checked
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checked
  obtain ⟨numericPath, proved⟩ := checked
  have edges := Relations.gaps_sound models.relations models.assumptions
  have target := (RelationalGuards.canonical_read models.relations.2 goal.target).trans right
  refine ⟨numericPath, ?_⟩
  cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at proved ⊢
  · obtain ⟨x, z, findLeft, findRight, ordered⟩ := RelationalGaps.witnessed_sound edges proved
    rw [target] at findRight
    cases findRight
    exact ⟨x, (RelationalGuards.canonical_read models.relations.2 _).symm.trans findLeft, ordered⟩
  · obtain ⟨z, x, findRight, findLeft, ordered⟩ := RelationalGaps.witnessed_sound edges proved
    rw [target] at findRight
    cases findRight
    exact ⟨x, (RelationalGuards.canonical_read models.relations.2 _).symm.trans findLeft, ordered⟩

private theorem provesGapCall_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {ctx : Context} {env : Env} {v : Value} {r : Result} {y : Int} {reverse : Bool} {gap : Int}
    (helpers : BindingModels file facts) (models : ctx.Models env)
    (right : goal.target.read env = some (.number y))
    (checked : provesGapCall file facts goal ty ctx v reverse gap = true)
    (ev : SourceEvaluates file true env v ty r) :
    ∃ x, r = .number x ∧ (if reverse then y + gap ≤ x else x + gap ≤ y) := by
  have distinct : (returned goal).text ≠ goal.right.text := by
    intro same
    have lengths := congrArg String.length same
    simp [returned] at lengths
  obtain ⟨_, x, found, cmp⟩ := provesGapPath_read (models.bind helpers ev) (target_bind distinct right) checked
  exact ⟨x, by simpa [RelationalGuards.Path.read, RelationalGuards.Path.names, Result.project] using found, cmp⟩

private theorem check_sound {file : File} {facts : BindingFacts}
    {y : Int} (helpers : BindingModels file facts) :
    ∀ fuel {goal ty ctx env steps ret r}, (ctx : Context).Models env → goal.target.read env = some (.number y) →
      check file facts goal ty fuel ctx steps ret = true →
      SourceEvaluatesBody file true env steps ret ty r →
      ∃ x shift, r = .number x ∧ goal.offset.read env = some shift ∧
        Relations.compare goal.comparison x (y + shift) = true
  | 0, _, _, _, _, _, _, _, _, _, ok, _ => by simp [check] at ok
  | fuel + 1, goal, ty, ctx, env, steps, ret, r, models, right, ok, run => by
    cases steps with
    | nil =>
      cases run with
      | ret ev =>
        cases ret <;> simp only [check] at ok <;> try contradiction
        case path head parts =>
          simp only [Bool.or_eq_true] at ok
          rcases ok with ordinary | weighted
          · cases selected : goal.orderAt ctx <;> simp [selected] at ordinary
            rename_i order
            obtain ⟨shift, read, ordered⟩ := Goal.orderAt_sound models selected
            obtain ⟨noChoice, x, found, cmp⟩ := provesPath_read (goal := { goal with comparison := order }) models right ordinary
            exact ⟨x, shift, by simpa [Result.project] using
              RelationalGuards.read_evaluated_path (suffix := []) noChoice (by simpa using found) ev, read, ordered x y cmp⟩
          · cases selected : goal.gapAt ctx <;> simp [selected] at weighted
            rename_i pair
            obtain ⟨reverse, gap⟩ := pair
            obtain ⟨shift, read, ordered⟩ := Goal.gapAt_sound models selected
            obtain ⟨noChoice, x, found, cmp⟩ := provesGapPath_read models right weighted
            exact ⟨x, shift, by simpa [Result.project] using
              RelationalGuards.read_evaluated_path (suffix := []) noChoice (by simpa using found) ev, read, ordered x y cmp⟩
        case ifValue op left rhs operand yes no pos =>
          simp only [Bool.and_eq_true] at ok
          cases ev with
          | ifValue _ first second body =>
            dsimp only at body
            split at body
            · rename_i taken
              exact check_sound helpers fuel (models.refine first second taken) right ok.1 body
            · rename_i skipped
              exact check_sound helpers fuel (models.refine first second (by simpa using skipped)) right ok.2 body
        case matchValue subject parts arms pos =>
          cases ev with
          | matchLocal _ _ found branch | matchGlobal _ _ _ _ found branch =>
            exact check_sound helpers fuel models right (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
        case forValue item collection collectionType acc initial body pos =>
          cases selected : goal.orderAt ctx <;> simp only [selected] at ok <;> try contradiction
          rename_i order
          simp only [Bool.and_eq_true, bne_iff_ne] at ok
          obtain ⟨⟨⟨itemNot, accNot⟩, starts⟩, turns⟩ := ok
          obtain ⟨shift, read, ordered⟩ := Goal.orderAt_sound models selected
          -- What the comparison without its offset says of a value.
          have plain : ∀ {env' : Env} {q : Result},
              (∃ x s, q = .number x ∧ (goal.unshifted order).offset.read env' = some s ∧
                Relations.compare (goal.unshifted order).comparison x (y + s) = true) →
              ∃ x, q = .number x ∧ Relations.compare order x y = true := by
            rintro _ _ ⟨x, s, result, none, compared⟩
            have zero : 0 = s := by simpa [Goal.unshifted, Offset.read] using none
            exact ⟨x, result, by simpa [Goal.unshifted, ← zero] using compared⟩
          cases ev with
          | forValue _ _ _ first folded =>
            have started := plain (check_sound helpers fuel (goal := goal.unshifted order) models right starts (.ret first))
            obtain ⟨x, result, compared⟩ := folded.keeps
              (holds := fun q => ∃ x, q = .number x ∧ Relations.compare order x y = true)
              (by
                intro value state next held turn
                have itemBound := target_bind (r := value) itemNot right
                have next := (models.bindUnknown (name := item.text)
                  (type := (file.iterationItem? collectionType).getD "") (r := value)).bindUnknown
                    (name := acc.text) (type := ty) (r := state)
                have known := next.recordResult (goal := goal.unshifted order) (n := acc) (proved := true)
                  accNot itemBound (fun _ => held)
                exact plain (check_sound helpers fuel (goal := goal.unshifted order) known
                  (target_bind (r := state) accNot itemBound) turns turn))
              started
            exact ⟨x, shift, result, read, ordered x y compared⟩
        case call | method =>
          simp only [Bool.or_eq_true] at ok
          rcases ok with ordinary | weighted
          · cases selected : goal.orderAt ctx <;> simp [selected] at ordinary
            rename_i order
            obtain ⟨shift, read, ordered⟩ := Goal.orderAt_sound models selected
            obtain ⟨x, result, cmp⟩ := provesCall_sound (goal := { goal with comparison := order }) helpers models right ordinary ev
            exact ⟨x, shift, result, read, ordered x y cmp⟩
          · cases selected : goal.gapAt ctx <;> simp [selected] at weighted
            rename_i pair
            obtain ⟨reverse, gap⟩ := pair
            obtain ⟨shift, read, ordered⟩ := Goal.gapAt_sound models selected
            obtain ⟨x, result, cmp⟩ := provesGapCall_sound helpers models right weighted ev
            exact ⟨x, shift, result, read, ordered x y cmp⟩
    | cons step rest =>
      cases step <;> simp only [check, Bool.and_eq_true, bne_iff_ne] at ok <;> try contradiction
      case bind n t v =>
        cases run with
        | bind value body =>
          obtain ⟨⟨different, preserves⟩, ok⟩ := ok
          have bound := models.bind (n := n) helpers value
          cases order : goal.orderAt ctx with
          | none =>
            simp only [order] at ok
            obtain ⟨x, shift, result, read, cmp⟩ := check_sound helpers fuel bound (target_bind different right) ok body
            exact ⟨x, shift, result, (Offset.read_bind preserves).symm.trans read, cmp⟩
          | some cmp =>
            simp only [order] at ok
            have next := bound.recordResult (goal := goal.unshifted cmp)
              (proved := isBranch v && check file facts (goal.unshifted cmp) t.text fuel ctx [] v) different right (by
              intro proof
              simp only [Bool.and_eq_true] at proof
              obtain ⟨x, shift, result, read, compared⟩ := check_sound helpers fuel (goal := goal.unshifted cmp) models right proof.2 (.ret value)
              have zero : 0 = shift := by simpa [Goal.unshifted, Offset.read] using read
              exact ⟨x, result, by simpa [Goal.unshifted, ← zero] using compared⟩)
            obtain ⟨x, shift, result, read, compared⟩ := check_sound helpers fuel next (target_bind different right) ok body
            exact ⟨x, shift, result, (Offset.read_bind preserves).symm.trans read, compared⟩

theorem provesBody_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {ret : Value} {r : Result} {y : Int} (helpers : BindingModels file facts) {ctx env steps}
    (models : (ctx : Context).Models env) (right : goal.target.read env = some (.number y))
    (checked : provesBody file facts goal ty ctx ret steps = true)
    (run : SourceEvaluatesBody file true env steps ret ty r) :
    ∃ x shift, r = .number x ∧ goal.offset.read env = some shift ∧
      Relations.compare goal.comparison x (y + shift) = true :=
  check_sound helpers _ models right checked run

end Buttermilk.Verification.RelationalReturns
