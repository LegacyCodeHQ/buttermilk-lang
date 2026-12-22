import Buttermilk.OrderingClaim

/-! A numeric return can use the same local ordering facts as a call. -/
namespace Buttermilk.Verification.RelationalReturns

open RelationalGuards (Path)

structure Goal where
  subject : Name
  right : Name
  parts : List Name
  comparison : Comparison

def Goal.target (goal : Goal) : Path :=
  ⟨goal.right.text, goal.parts.map Name.text⟩

def goalFor (file : File) (f : FnDecl) (claim : Claim) : Option Goal :=
  match claim.given, claim.holds with
  | none, .compare (.path subject []) op (.path right parts) =>
    if subject.text == "result" && right.text != "result" &&
        (OrderingClaim.inputType file f.params right parts).any (intBacked file) &&
        intBacked file f.result.text then
      some ⟨subject, right, parts, op⟩
    else none
  | _, _ => none

theorem goalFor_details {file : File} {f : FnDecl} {c : Claim} {goal : Goal}
    (selected : goalFor file f c = some goal) :
    c.given = none ∧
      c.holds = .compare (.path goal.subject []) goal.comparison (.path goal.right goal.parts) ∧
      goal.subject.text = "result" ∧ goal.right.text ≠ "result" ∧
      (OrderingClaim.inputType file f.params goal.right goal.parts).any (intBacked file) = true := by
  unfold goalFor at selected
  split at selected <;> try contradiction
  split at selected <;> try contradiction
  rename_i valid
  cases selected
  simp_all [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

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

private def check (file : File) (facts : BindingFacts) (goal : Goal) (ty : String) :
    Nat → Context → List Step → Value → Bool
  | fuel + 1, ctx, .bind n t v :: rest, ret =>
    n.text != goal.right.text && check file facts goal ty fuel (ctx.bind file facts n t v) rest ret
  | _ + 1, ctx, [], .path name parts => provesPath file goal ty ctx name parts
  | fuel + 1, ctx, [], .ifValue op left right operandType yes no _ =>
    check file facts goal ty fuel (ctx.refine file operandType op.op true left right) (yes.steps.getD []) yes.result &&
    check file facts goal ty fuel (ctx.refine file operandType op.op false left right) (no.steps.getD []) no.result
  | fuel + 1, ctx, [], .matchValue _ arms _ =>
    arms.all fun arm => check file facts goal ty fuel ctx (arm.steps.getD []) arm.result
  | _ + 1, ctx, [], v@(.call ..) | _ + 1, ctx, [], v@(.method ..) =>
    provesCall file facts goal ty ctx v
  | _, _, _, _ => false

def provesBody (file : File) (facts : BindingFacts) (goal : Goal) (ty : String)
    (ctx : Context) (ret : Value) (steps : List Step) : Bool :=
  check file facts goal ty 256 ctx steps ret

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
          exact check_sound helpers fuel (models.bind helpers value) (target_bind ok.1 right) ok.2 body

theorem provesBody_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {ret : Value} {r : Result} {y : Int} (helpers : BindingModels file facts) {ctx env steps}
    (models : (ctx : Context).Models env) (right : goal.target.read env = some (.number y))
    (checked : provesBody file facts goal ty ctx ret steps = true)
    (run : SourceEvaluatesBody file true env steps ret ty r) :
    ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true :=
  check_sound helpers _ models right checked run

end Buttermilk.Verification.RelationalReturns
