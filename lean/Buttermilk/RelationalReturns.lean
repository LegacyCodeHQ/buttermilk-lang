import Buttermilk.OrderingClaim

/-! A numeric return can use the same local ordering facts as a call. -/
namespace Buttermilk.Verification.RelationalReturns

open RelationalGuards (Path)

inductive Offset where
  | none
  | term (subtract : Bool) (op : OpSym) (value : Value)

def constantOffset (scope : Scope) : Value → Option Int
  | .number text _ => text.toInt?
  | .path name [] => do
    guard (name.text != "result")
    let b ← (scope.lookup name.text).join
    if b.lo == b.hi then some b.lo else none
  | _ => none

def Offset.amount (scope : Scope) : Offset → Option Int
  | .none => some 0
  | .term subtract _ value => (constantOffset scope value).map fun n => if subtract then -n else n

def Offset.apply (base : Value) : Offset → Value
  | .none => base
  | .term _ op value => .binary op base value

private def splitRight : Value → Option (Name × List Name × Offset)
  | .path right parts => some (right, parts, .none)
  | .binary op (.path right parts) value =>
    if op.op == .plus || op.op == .minus then some (right, parts, .term (op.op == .minus) op value)
    else none
  | _ => none

private theorem splitRight_details {rhs : Value} {right : Name} {parts : List Name} {offset : Offset}
    (parsed : splitRight rhs = some (right, parts, offset)) :
    rhs = offset.apply (.path right parts) ∧
      (∀ sub op value, offset = .term sub op value →
        (op.op = .minus ∧ sub = true) ∨ (op.op = .plus ∧ sub = false)) := by
  unfold splitRight at parsed
  split at parsed <;> try contradiction
  · cases parsed
    simp [Offset.apply]
  · split at parsed <;> try contradiction
    rename_i accepted
    cases parsed
    simp only [Bool.or_eq_true, beq_iff_eq] at accepted
    refine ⟨rfl, ?_⟩
    intro sub op value equal
    cases equal
    rcases accepted with plus | minus
    · exact Or.inr ⟨plus, by simp [plus]⟩
    · exact Or.inl ⟨minus, by simp [minus]⟩

theorem constantOffset_sound {scope : Scope} {env : Env} {value : Value} {k : Int}
    (models : Verification.Models scope env) (known : constantOffset scope value = some k) :
    (∃ text pos, value = .number text pos ∧ text.toInt? = some k) ∨
      ∃ name, value = .path name [] ∧ name.text ≠ "result" ∧ env.lookup name.text = some (.number k) := by
  unfold constantOffset at known
  split at known <;> try contradiction
  · exact Or.inl ⟨_, _, rfl, known⟩
  · rename_i name
    simp only [Option.bind_eq_bind, guard, Option.pure_def] at known
    split at known <;> try contradiction
    rename_i distinct
    simp only [Option.bind_some] at known
    cases found : scope.lookup name.text with
    | none => simp [found] at known
    | some entry =>
      cases entry with
      | none => simp [found] at known
      | some b =>
        simp only [found, Option.join_some, Option.bind_some] at known
        split at known <;> try contradiction
        rename_i equal
        cases known
        have modeled := models name.text
        rw [found] at modeled
        obtain ⟨r, read, within⟩ := modeled
        cases r <;> simp [Bounds.contains] at within
        rename_i x
        have same : x = b.lo := by simp only [beq_iff_eq] at equal; omega
        exact Or.inr ⟨name, rfl, by simpa using distinct, same ▸ read⟩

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

structure Goal where
  subject : Name
  right : Name
  parts : List Name
  offset : Offset
  shift : Int
  requested : Comparison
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
  let shift ← offset.amount (contractScope file f)
  let order ← orderFor op shift
  return ⟨subject, right, parts, offset, shift, op, order⟩

theorem goalFor_details {file : File} {f : FnDecl} {c : Claim} {goal : Goal}
    (selected : goalFor file f c = some goal) :
    c.given = none ∧ c.holds = .compare (.path goal.subject []) goal.requested
      (goal.offset.apply (.path goal.right goal.parts)) ∧
      goal.subject.text = "result" ∧ goal.right.text ≠ "result" ∧
      (OrderingClaim.inputType file f.params goal.right goal.parts).any (intBacked file) = true ∧
      goal.offset.amount (contractScope file f) = some goal.shift ∧
      (∀ sub op value, goal.offset = .term sub op value →
        (op.op = .minus ∧ sub = true) ∨ (op.op = .plus ∧ sub = false)) ∧
      (∀ x y, Relations.compare goal.comparison x y = true →
        Relations.compare goal.requested x (y + goal.shift) = true) := by
  unfold goalFor at selected
  simp only [Option.bind_eq_bind, Option.pure_def] at selected
  obtain ⟨⟨subject, op, rhs⟩, clause, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨⟨right, parts, offset⟩, parsed, selected⟩ := Option.bind_eq_some_iff.mp selected
  simp only [guard] at selected
  split at selected <;> try contradiction
  rename_i eligible
  simp only [Option.pure_def, Option.bind_some] at selected
  obtain ⟨shift, amount, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨order, guarded, selected⟩ := Option.bind_eq_some_iff.mp selected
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
    eligible.1.2, amount, arithmetic, fun _ _ => orderFor_sound guarded⟩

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
  | .ifValue .. | .matchValue .. => true
  | _ => false

private def resultComparison (goal : Goal) (name : Name) : Predicate :=
  { subject := name, parameter := some goal.right, field := goal.parts.head?, fieldTail := goal.parts.drop 1
    comparison := goal.comparison, literal := "0", position := goal.subject.position }

private def Context.recordResult (ctx : Context) (goal : Goal) (name : Name) (proved : Bool) : Context :=
  if proved then { ctx with assumptions := resultComparison goal name :: ctx.assumptions } else ctx

private def check (file : File) (facts : BindingFacts) (goal : Goal) (ty : String) :
    Nat → Context → List Step → Value → Bool
  | fuel + 1, ctx, .bind n t v :: rest, ret =>
    n.text != goal.right.text &&
      let proved := isBranch v && check file facts goal t.text fuel ctx [] v
      check file facts goal ty fuel ((ctx.bind file facts n t v).recordResult goal n proved) rest ret
  | _ + 1, ctx, [], .path name parts => provesPath file goal ty ctx name parts
  | fuel + 1, ctx, [], .ifValue op left right operandType yes no _ =>
    check file facts goal ty fuel (ctx.refine file operandType op.op true left right) (yes.steps.getD []) yes.result &&
    check file facts goal ty fuel (ctx.refine file operandType op.op false left right) (no.steps.getD []) no.result
  | fuel + 1, ctx, [], .matchValue _ arms _ =>
    arms.all fun arm => check file facts goal ty fuel ctx (arm.steps.getD []) arm.result
  | _ + 1, ctx, [], v@(.call ..) | _ + 1, ctx, [], v@(.method ..) =>
    provesCall file facts goal ty ctx v
  | _, _, _, _ => false

mutual
private def valueDepth : Value → Nat
  | .ifValue _ _ _ _ ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    1 + max (stepsDepth (yesSteps.getD []) + valueDepth yes) (stepsDepth (noSteps.getD []) + valueDepth no)
  | .matchValue _ arms _ => 1 + armsDepth arms
  | _ => 1
termination_by v => sizeOf v
decreasing_by
  all_goals
    simp_wf
    first | omega | have smaller := defaultStepsSize yesSteps; omega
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

private theorem forgetAssumptions_sound {assumptions : List Predicate} {env : Env}
    {name : String} {r : Result} (models : AssumptionsHold assumptions env) :
    AssumptionsHold (forgetSumName name assumptions) ((name, r) :: env) := by
  intro c member named
  obtain ⟨existing, kept⟩ := List.mem_filter.mp member
  cases parameter : c.parameter with
  | none => simp [parameter] at named
  | some rhs =>
    simp only [Bool.and_eq_true, parameter, Option.all_some] at kept
    have unaffected : (c.subject.text == name) = false ∧ (rhs.text == name) = false := by
      simpa [bne] using kept.1
    simpa [Relations.holds, parameter, List.lookup_cons, unaffected.1, unaffected.2] using
      (show Relations.holds env c = true from models c existing named)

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
    · exact forgetAssumptions_sound models.assumptions c prior named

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

private theorem check_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {y : Int} (helpers : BindingModels file facts) :
    ∀ fuel {ctx env steps ret r}, (ctx : Context).Models env → goal.target.read env = some (.number y) →
      check file facts goal ty fuel ctx steps ret = true →
      SourceEvaluatesBody file true env steps ret ty r →
      ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true
  | 0, _, _, _, _, _, _, _, ok, _ => by simp [check] at ok
  | fuel + 1, ctx, env, steps, ret, r, models, right, ok, run => by
    cases steps with
    | nil =>
      cases run with
      | ret ev =>
        cases ret <;> simp only [check] at ok <;> try contradiction
        case path head parts =>
          obtain ⟨noChoice, x, found, cmp⟩ := provesPath_read models right ok
          exact ⟨x, by simpa [Result.project] using
            RelationalGuards.read_evaluated_path (suffix := []) noChoice (by simpa using found) ev, cmp⟩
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
        case matchValue subject arms pos =>
          cases ev with
          | matchLocal _ _ found branch | matchGlobal _ _ _ _ found branch =>
            exact check_sound helpers fuel models right (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
        case call => exact provesCall_sound helpers models right ok ev
        case method => exact provesCall_sound helpers models right ok ev
    | cons step rest =>
      cases step <;> simp only [check, Bool.and_eq_true, bne_iff_ne] at ok <;> try contradiction
      case bind n t v =>
        cases run with
        | bind value body =>
          refine check_sound helpers fuel ((models.bind helpers value).recordResult ok.1 right ?_)
            (target_bind ok.1 right) ok.2 body
          intro proved
          simp only [Bool.and_eq_true] at proved
          exact check_sound helpers fuel models right proved.2 (.ret value)

theorem provesBody_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {ret : Value} {r : Result} {y : Int} (helpers : BindingModels file facts) {ctx env steps}
    (models : (ctx : Context).Models env) (right : goal.target.read env = some (.number y))
    (checked : provesBody file facts goal ty ctx ret steps = true)
    (run : SourceEvaluatesBody file true env steps ret ty r) :
    ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true :=
  check_sound helpers _ models right checked run

end Buttermilk.Verification.RelationalReturns
