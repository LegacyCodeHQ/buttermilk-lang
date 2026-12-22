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

mutual
def provesValue (file : File) (facts : BindingFacts) (goal : Goal) (ty : String)
    (ctx : Context) : Value → Bool
  | .path name parts => provesPath file goal ty ctx name parts
  | .ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    provesBody file facts goal ty (ctx.refine file operandType op.op true left right) yes (yesSteps.getD []) &&
    provesBody file facts goal ty (ctx.refine file operandType op.op false left right) no (noSteps.getD [])
  | _ => false
termination_by ret => sizeOf ret
decreasing_by
  all_goals
    simp_wf
    first | have smaller := defaultStepsSize yesSteps; omega
          | have smaller := defaultStepsSize noSteps; omega

def provesBody (file : File) (facts : BindingFacts) (goal : Goal) (ty : String)
    (ctx : Context) (ret : Value) : List Step → Bool
  | [] => provesValue file facts goal ty ctx ret
  | .bind n t v :: rest =>
    n.text != goal.right.text && provesBody file facts goal ty (ctx.bind file facts n t v) ret rest
  | _ => false
termination_by steps => sizeOf ret + sizeOf steps
end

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

private theorem provesPath_sound {file : File} {goal : Goal} {ty : String} {ctx : Context}
    {env : Env} {name : Name} {parts : List Name} {r : Result} {y : Int}
    (models : ctx.Models env) (right : goal.target.read env = some (.number y))
    (checked : provesPath file goal ty ctx name parts = true)
    (ev : SourceEvaluates file true env (.path name parts) ty r) :
    ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true := by
  unfold provesPath at checked
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at checked
  obtain ⟨noChoice, proved⟩ := checked
  have state := Relations.withAssumptions_sound models.relations models.assumptions
  have value {x : Int} (known : (Path.mk name.text (parts.map Name.text)).read env = some (.number x)) :
      r = .number x := by
    simpa [Result.project] using
      RelationalGuards.read_evaluated_path (suffix := []) noChoice (by simpa using known) ev
  rcases proved with ⟨same, reflexivity⟩ | related
  · have left : (Path.mk name.text (parts.map Name.text)).read env = some (.number y) := by
      rw [← RelationalGuards.canonical_read state.2 _, same, RelationalGuards.canonical_read state.2 _, right]
    exact ⟨y, value left, by revert reflexivity; cases goal.comparison <;> simp [reflexive, Relations.compare, RelationalGuards.compare]⟩
  · obtain ⟨x, y', readLeft, readRight, comparison⟩ := RelationalGuards.proves_sound state related
    rw [right] at readRight
    cases readRight
    exact ⟨x, value readLeft, comparison⟩

mutual
private theorem provesValue_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {ctx : Context} {env : Env} {ret : Value} {r : Result} {y : Int}
    (helpers : BindingModels file facts) (models : ctx.Models env)
    (right : goal.target.read env = some (.number y))
    (checked : provesValue file facts goal ty ctx ret = true)
    (ev : SourceEvaluates file true env ret ty r) :
    ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true := by
  cases shape : ret <;> rw [shape] at checked ev <;> (try simp only [provesValue] at checked) <;> try contradiction
  case path name parts => exact provesPath_sound models right checked ev
  case ifValue op left rightValue operandType yes no pos =>
    obtain ⟨yesSteps, yes⟩ := yes
    obtain ⟨noSteps, no⟩ := no
    simp only [provesValue, Bool.and_eq_true] at checked
    cases ev with
    | ifValue _ first second body =>
      dsimp only at body
      obtain ⟨takenCheck, skippedCheck⟩ := checked
      split at body
      · rename_i taken
        exact provesBody_sound helpers (models.refine first second taken) right takenCheck body
      · rename_i skipped
        exact provesBody_sound helpers (models.refine first second (by simpa using skipped)) right skippedCheck body
termination_by sizeOf ret
decreasing_by
  all_goals
    simp_wf
    rw [shape]
    simp_wf
    have yesSize := defaultStepsSize yesSteps
    have noSize := defaultStepsSize noSteps
    omega

theorem provesBody_sound {file : File} {facts : BindingFacts} {goal : Goal} {ty : String}
    {ret : Value} {r : Result} {y : Int} (helpers : BindingModels file facts) :
    ∀ {ctx env steps}, ctx.Models env → goal.target.read env = some (.number y) →
      provesBody file facts goal ty ctx ret steps = true →
      SourceEvaluatesBody file true env steps ret ty r →
      ∃ x, r = .number x ∧ Relations.compare goal.comparison x y = true
  | _, _, [], models, right, checked, .ret ev => provesValue_sound helpers models right (by simpa only [provesBody] using checked) ev
  | _, _, .bind n t v :: rest, models, right, checked, .bind value body => by
    simp only [provesBody, Bool.and_eq_true, bne_iff_ne] at checked
    have different : (goal.right.text == n.text) = false := beq_eq_false_iff_ne.mpr (Ne.symm checked.1)
    exact provesBody_sound helpers (models.bind helpers value)
      (by simpa [Goal.target, RelationalGuards.Path.read, List.lookup_cons, different] using right) checked.2 body
  | _, _, .call .. :: _, _, _, checked, _ => by simp [provesBody] at checked
  | _, _, .ask .. :: _, _, _, checked, _ => by simp [provesBody] at checked
termination_by _ _ steps _ _ _ _ => sizeOf ret + sizeOf steps
end

end Buttermilk.Verification.RelationalReturns
