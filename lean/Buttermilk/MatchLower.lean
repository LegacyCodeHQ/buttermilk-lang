import Buttermilk.RunPrefix
import Buttermilk.MatchRun
import Std.Data.String.ToNat

/-!
# Lowering matches

Lowering a function puts a match in the function's step list. Its subject is
read once, and its arm steps stay inside the corresponding IR arm. To preserve
evaluation order, an operand's computed value is stored before the next
operand starts.
-/

namespace Buttermilk.IR

/-- Lowering can only advance the supply of fresh temporary names. -/
private def Lower (α : Type) := (start : Nat) → α × { next : Nat // start ≤ next }

private instance : Monad Lower where
  pure a := fun start => (a, ⟨start, Nat.le_refl _⟩)
  bind first rest := fun start =>
    let (value, next) := first start
    let (out, finish) := rest value next.val
    (out, ⟨finish.val, Nat.le_trans next.property finish.property⟩)

private def Lower.run (action : Lower α) (start : Nat) : α × Nat :=
  let (value, finish) := action start
  (value, finish.val)

private theorem Lower.run_le (action : Lower α) (start : Nat) : start ≤ (action.run start).2 :=
  (action start).2.property

private structure Computation where
  steps : List Step
  value : Expr

private def temporary (n : Nat) : String := "bmMatch" ++ n.repr ++ "_"

private theorem temporary_injective {n m : Nat} (same : temporary n = temporary m) : n = m :=
  Nat.repr_injective ((String.append_right_inj "bmMatch").mp ((String.append_left_inj "_").mp same))

private def freshName : Lower String := fun start =>
  (temporary start, ⟨start + 1, Nat.le_succ _⟩)

private def save (position : Position) (type : String) (computation : Computation) :
    Lower Computation := do
  let name ← freshName
  pure ⟨computation.steps ++ [.bind name type (atOf position) computation.value],
    .ref .local name type⟩

private def Protected (start : Nat) (name : String) : Prop :=
  ∀ n, start ≤ n → name ≠ temporary n

private def Keeps (start : Nat) (before after : RuntimeEnv) : Prop :=
  ∀ name, Protected start name → after.lookup name = before.lookup name

private theorem keeps_refl (start : Nat) (env : RuntimeEnv) : Keeps start env env :=
  fun _ _ => rfl

private theorem keeps_at (h : Keeps finish before after) (le : start ≤ finish) :
    Keeps start before after := fun name safe =>
  h name (fun n hn => safe n (Nat.le_trans le hn))

private theorem keeps_trans (first : Keeps start before middle) (second : Keeps start middle after) :
    Keeps start before after := fun name safe =>
  (second name safe).trans (first name safe)

private theorem keeps_fresh (le : start ≤ next) (value : Result) :
    Keeps start env ((temporary next, value) :: env) := by
  intro name safe
  have ne := safe next le
  have different : (name == temporary next) = false := by simpa using ne
  simp [List.lookup_cons, different]

private theorem keeps_saved (keep : Keeps next before after) (earlier : n < next) :
    after.lookup (temporary n) = before.lookup (temporary n) := by
  apply keep
  intro m hm eq
  have := temporary_injective eq
  omega

private def Computes (p : Program) (answers : List Answer) (code : Computation) (start : Nat)
    (before : RuntimeEnv) (calls : List Call) (result : Result) : Prop :=
  ∃ after, RunPrefix p answers code.steps before after calls ∧ Keeps start before after ∧
    EvalIR p after code.value result

private theorem Computes.run (computed : Computes p answers code start before calls result) :
    RunsBodyIR p answers code.value before code.steps calls result := by
  obtain ⟨after, firstSteps, _, value⟩ := computed
  simpa using firstSteps.run (RunsBodyIR.nil value)

private theorem computes_value (value : EvalIR p env expr result) :
    Computes p answers ⟨[], expr⟩ start env [] result :=
  ⟨env, RunPrefix.nil, keeps_refl start env, value⟩

private theorem keep_after_save (keep : Keeps start before after) (fresh : start ≤ n) :
    Keeps start before ((temporary n, result) :: after) :=
  keeps_trans keep (keeps_fresh fresh result)

/-- A saved operand is still readable after every later computation, including
when those computations run effects or allocate further temporaries. -/
private theorem compute_save (code : Computation) (p : Program) (answers : List Answer)
    (env : RuntimeEnv) (calls : List Call) (r : Result) (pos : Position) (type : String)
    (start next : Nat) (order : start ≤ next) (evaluated : Computes p answers code start env calls r) :
    let saved := ((save pos type code).run next).1
    ∃ after, RunPrefix p answers saved.steps env after calls ∧ Keeps start env after ∧
      ∀ later, Keeps (next + 1) after later → EvalIR p later saved.value r := by
  obtain ⟨middle, firstSteps, keeps, value⟩ := evaluated
  refine ⟨(temporary next, r) :: middle, ?_, keep_after_save keeps order, ?_⟩
  · have joined : RunPrefix p answers
        (code.steps ++ [.bind (temporary next) type (atOf pos) code.value])
        env ((temporary next, r) :: middle) (calls ++ []) :=
      firstSteps.then (RunPrefix.bind value)
    change RunPrefix p answers (code.steps ++ [.bind (temporary next) type (atOf pos) code.value])
      env ((temporary next, r) :: middle) calls
    rw [List.append_nil] at joined
    exact joined
  · intro later preserve
    have read := keeps_saved preserve (Nat.lt_succ_self next)
    exact .scoped (by simp) (by simpa using read)

private def scopedName (file : File) (kind : String → RefKind) (scope : ValueScope)
    (head : Name) (parts : List Name) : Expr :=
  match parts, scope.choices.lookup head.text with
  | part :: rest, some _ =>
    let base := lowerName file kind scope.values head []
    let partType := (scope.follow file head [part]).getD ""
    lowerParts file (.part base part.text partType) partType rest
  | _, _ => lowerName file kind scope.values head parts

private def platformArgument (file : File) (kind : String → RefKind) (scope : ValueScope) :
    Value → Expr
  | .path head parts => scopedName file kind scope head parts
  | _ => .number 0 ""

mutual
private def compute (file : File) (kind : String → RefKind) (scope : ValueScope) :
    Value → String → Lower Computation
  | .number text _, type => pure ⟨[], .number text.toInt! type⟩
  | .text text _, type => pure ⟨[], .text text type⟩
  | .parts fields _, type => do
    let (steps, fields) ← computeFields file kind scope fields (file.partTypes type)
    pure ⟨steps, .parts type fields⟩
  | .tag tag fields, type => do
    let (steps, fields) ← computeFields file kind scope fields (file.choicePartTypes type tag.text)
    pure ⟨steps, .tag type tag.text fields⟩
  | .path head parts, type =>
    if parts.isEmpty && (choiceOf? file type head.text).isSome then pure ⟨[], .tag type head.text []⟩
    else pure ⟨[], scopedName file kind scope head parts⟩
  | .binary op left right, type => do
    let a ← save left.position type (← compute file kind scope left type)
    let b ← save right.position type (← compute file kind scope right type)
    pure ⟨a.steps ++ b.steps,
      .call type op.op (if isStored file type then .primitive else .defined) a.value b.value⟩
  | .call name arguments, type => do
    let (steps, arguments) ← computeArgs file kind scope arguments (file.paramTypes name.text)
    pure ⟨steps, .apply name.text arguments type⟩
  | .list items _, type => do
    let itemType := (file.listItem? type).getD ""
    let (steps, items) ← computeArgs file kind scope items (List.replicate items.length itemType)
    pure ⟨steps, .list type items⟩
  | .method target name arguments receiver, type => do
    let key := methodKey receiver name.text
    let recv ← save target.position receiver (← compute file kind scope target receiver)
    let (steps, arguments) ← computeArgs file kind scope arguments ((file.paramTypes key).drop 1)
    pure ⟨recv.steps ++ steps, .apply key (recv.value :: arguments) type⟩
  | .matchValue subject arms position, type => do
    let arms ← computeArms file kind scope subject type arms
    let name ← freshName
    pure ⟨[.select name type (atOf position) (scopedName file kind scope subject []) arms],
      .ref .local name type⟩
termination_by value _ => sizeOf value

private def computeArgs (file : File) (kind : String → RefKind) (scope : ValueScope) :
    List Value → List String → Lower (List Step × List Expr)
  | [], _ => pure ([], [])
  | value :: rest, types => do
    let type := types.headD ""
    let value ← save value.position type (← compute file kind scope value type)
    let (steps, expressions) ← computeArgs file kind scope rest types.tail
    pure (value.steps ++ steps, value.value :: expressions)
termination_by values _ => sizeOf values

private def computeFields (file : File) (kind : String → RefKind) (scope : ValueScope) :
    List (Name × Value) → List String → Lower (List Step × List (String × Expr))
  | [], _ => pure ([], [])
  | (name, value) :: rest, types => do
    let type := types.headD ""
    let value ← save value.position type (← compute file kind scope value type)
    let (steps, fields) ← computeFields file kind scope rest types.tail
    pure (value.steps ++ steps, (name.text, value.value) :: fields)
termination_by fields _ => sizeOf fields

private def computeArm (file : File) (kind : String → RefKind) (scope : ValueScope)
    (subject : Name) (type : String) : MatchArm Value → Lower (String × (List Step × Expr))
  | ⟨tag, none, value⟩ => do
    let value ← compute file kind (scope.select file subject tag) value type
    pure (tag.text, (value.steps, value.value))
  | ⟨tag, some steps, value⟩ => do
    let value ← computeBody file kind (scope.select file subject tag) value type steps
    pure (tag.text, (value.steps, value.value))
termination_by arm => sizeOf arm

private def computeArms (file : File) (kind : String → RefKind) (scope : ValueScope)
    (subject : Name) (type : String) : List (MatchArm Value) → Lower (List (String × (List Step × Expr)))
  | [] => pure []
  | arm :: rest => do
    let arm ← computeArm file kind scope subject type arm
    let rest ← computeArms file kind scope subject type rest
    pure (arm :: rest)
termination_by arms => sizeOf arms

private def computeBody (file : File) (kind : String → RefKind) (scope : ValueScope)
    (ret : Value) (resultType : String) : List Buttermilk.Step → Lower Computation
  | [] => compute file kind scope ret resultType
  | .bind name type value :: rest => do
    let value ← compute file kind scope value type.text
    let body ← computeBody file kind (scope.bind name.text type.text) ret resultType rest
    pure ⟨value.steps ++ .bind name.text type.text (atOf name.position) value.value :: body.steps, body.value⟩
  | .call contract operation arguments :: rest => do
    let args := arguments.map (platformArgument file kind scope)
    let body ← computeBody file kind scope ret resultType rest
    pure ⟨.call contract.text operation.text (atOf contract.position) args :: body.steps, body.value⟩
  | .ask name type contract operation arguments :: rest => do
    let args := arguments.map (platformArgument file kind scope)
    let body ← computeBody file kind (scope.bind name.text type.text) ret resultType rest
    pure ⟨.ask name.text type.text (atOf name.position) contract.text operation.text args :: body.steps, body.value⟩
termination_by steps => sizeOf ret + sizeOf steps
end

private def ScopeAgreement (scope : ValueScope) (source target : RuntimeEnv) : Prop :=
  ScopeOK scope.values source ∧
    ∀ name, (scope.values.lookup name).isSome →
      Protected 0 name ∧ target.lookup name = source.lookup name

private theorem ScopeAgreement.keep (agree : ScopeAgreement scope source before)
    (keeps : Keeps n before after) : ScopeAgreement scope source after := by
  refine ⟨agree.1, fun name localName => ?_⟩
  obtain ⟨safe, found⟩ := agree.2 name localName
  exact ⟨safe, (keeps_at keeps (Nat.zero_le _) name safe).trans found⟩

private theorem sourceName_protected (valid : ValidLowerName name) : Protected start name := by
  obtain ⟨first, rest, spelling, lower, letters⟩ := valid
  intro n _ eq
  have mark : '_' ∈ (temporary n).toList := by simp [temporary, String.toList_append]
  rw [← eq, spelling, List.mem_cons] at mark
  rcases mark with same | restMark
  · subst first
    exact (by unfold IsAsciiLower; decide : ¬ IsAsciiLower '_') lower
  · exact (by unfold IsAsciiLetterOrDigit; decide : ¬ IsAsciiLetterOrDigit '_') (letters _ restMark)

private theorem discardedName_protected : Protected start "_" := by
  intro n _ eq
  have sizes := congrArg String.length eq
  simp [temporary, String.length_append] at sizes

private theorem ScopeAgreement.bind (agree : ScopeAgreement scope source target)
    (safe : Protected 0 name) :
    ScopeAgreement (scope.bind name type) ((name, value) :: source) ((name, value) :: target) := by
  refine ⟨scopeOK_cons agree.1 name type value, ?_⟩
  intro key known
  by_cases same : key = name
  · subst key
    exact ⟨safe, by simp⟩
  · have ne : (key == name) = false := by simpa using same
    have before : (scope.values.lookup key).isSome := by
      simpa [ValueScope.bind, List.lookup_cons, ne] using known
    obtain ⟨protectedName, lookups⟩ := agree.2 key before
    exact ⟨protectedName, by simpa [List.lookup_cons, ne] using lookups⟩

private theorem ScopeAgreement.select (agree : ScopeAgreement scope source target) (file : File)
    (subject tag : Name) : ScopeAgreement (scope.select file subject tag) source target := by
  unfold ValueScope.select
  split <;> exact agree

private theorem project_cons (value : Result) (part : Name) (rest : List Name) :
    value.project (part :: rest) = (value.project [part]).bind (·.project rest) := by
  cases value <;> simp only [Result.project]
  all_goals
    repeat first | split | rfl

private theorem part_eval (evaluation : EvalIR p env expr value)
    (partValue : value.project [part] = some result) : EvalIR p env (.part expr part.text type) result := by
  cases value with
  | number | text => cases partValue
  | parts fields =>
    simp only [Result.project] at partValue
    split at partValue
    · cases partValue
      exact .part evaluation (by assumption)
    · cases partValue
  | tag tag fields =>
    simp only [Result.project] at partValue
    split at partValue
    · cases partValue
      exact .choicePart evaluation (by assumption)
    · cases partValue
  | list items =>
    simp only [Result.project] at partValue
    split at partValue
    · cases partValue
      exact .count (by assumption) evaluation
    · split at partValue
      · cases items with
        | nil => simp at partValue
        | cons first rest =>
          simp at partValue
          subst result
          exact .first (by assumption) evaluation
      · cases partValue

private theorem scopedName_project (file : File) (kind : String → RefKind) (scope : ValueScope)
    (head : Name) (parts : List Name) (evaluation : EvalIR p env (lowerName file kind scope.values head []) value)
    (projection : value.project parts = some result) :
    EvalIR p env (scopedName file kind scope head parts) result := by
  have ordinary : EvalIR p env (lowerName file kind scope.values head parts) result := by
    unfold lowerName at evaluation ⊢
    split at evaluation <;> simp_all only [lowerParts] <;>
      exact lowerParts_eval file p env parts _ _ _ _ evaluation projection
  cases parts with
  | nil => exact ordinary
  | cons part rest =>
    cases active : scope.choices.lookup head.text with
    | none => simpa [scopedName, active] using ordinary
    | some choice =>
      simp only [scopedName, active]
      rw [project_cons, Option.bind_eq_some_iff] at projection
      obtain ⟨next, found, remaining⟩ := projection
      exact lowerParts_eval file p env rest _ _ _ _ (part_eval evaluation found) remaining

/-- Calls and global references compose with the value or body they invoke.
These hypotheses describe the already-executed dependencies of an expression. -/
private structure Dependencies (file : File) (p : Program) (answers : List Answer) where
  globalValue : ∀ {decl : Buttermilk.ValueDecl} {key type : String} {env : RuntimeEnv} {r : Result},
    file.values.find? (·.name.text == key) = some decl →
    Source.RunValue file answers [] decl.value decl.type.text [] r →
    EvalIR p env (.ref .value key type) r
  definedValue : ∀ {type op l r body a b result},
    file.definedOp? type op = some (l, r, body) →
    Source.RunValue file answers [(l.text, a), (r.text, b)] body type [] result →
    isStored file type = false ∧
    ∃ expr, p.definedOp? type op = some (l.text, r.text, expr) ∧
      EvalIR p [(l.text, a), (r.text, b)] expr result
  pureFunction : ∀ {key f args result},
    file.fnNamed? key = some f →
    Source.RunBody file answers (bindParams f.params args) f.steps f.returnValue f.result.text [] result →
    ∃ fn, p.functions.find? (·.name == key) = some fn ∧
      EvalBodyIR p (bindNames fn.params args) fn.steps fn.returnValue result

private theorem readName_lower (deps : Dependencies file p answers)
    (nonGlobal : ∀ name, kind name ≠ .value) (agrees : ScopeAgreement scope source env)
    (read : Source.ReadName file answers source head result) :
    EvalIR p env (lowerName file kind scope.values head []) result := by
  cases names : scope.values.lookup head.text with
  | none =>
    have missing : source.lookup head.text = none := by
      have known := agrees.1 head.text
      rw [names] at known
      cases lookup : source.lookup head.text with
      | none => rfl
      | some _ => simp [lookup] at known
    cases read with
    | «local» found => rw [missing] at found; contradiction
    | global _ declaration value =>
      simp only [lowerName, names, lowerParts]
      exact deps.globalValue declaration value
  | some type =>
    have same := agrees.2 head.text (by simp [names])
    have present := agrees.1 head.text
    rw [names] at present
    cases read with
    | «local» found =>
      simp only [lowerName, names, lowerParts]
      exact .scoped (nonGlobal _) (same.2.trans found)
    | global missing _ _ => simp [missing] at present

private def ArgsComputed (p : Program) (answers : List Answer) (steps : List Step) (args : List Expr)
    (start : Nat) (before : RuntimeEnv) (calls : List Call) (results : List Result) : Prop :=
  ∃ after, RunPrefix p answers steps before after calls ∧ Keeps start before after ∧ EvalArgsIR p after args results

private def FieldsComputed (p : Program) (answers : List Answer) (steps : List Step)
    (fields : List (String × Expr)) (start : Nat) (before : RuntimeEnv) (calls : List Call)
    (results : List (String × Result)) : Prop :=
  ∃ after, RunPrefix p answers steps before after calls ∧ Keeps start before after ∧
    EvalFieldsIR p after fields results

private def ValuesLower (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (source : RuntimeEnv) (allowed : Value → Prop) : Prop :=
  ∀ {value type calls r}, allowed value → Source.RunValue file answers source value type calls r →
    ∀ start before, ScopeAgreement scope source before →
      Computes p answers ((compute file kind scope value type).run start).1 start before calls r

/-- Each argument runs before the next one. A later argument can allocate
temporaries, but it cannot overwrite the result saved for an earlier argument. -/
private theorem computeArgs_lower (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (source : RuntimeEnv) :
    ∀ {args types calls results}, Source.RunArgs file answers source args types calls results →
      ValuesLower file p answers kind scope source (· ∈ args) →
      ∀ start before, ScopeAgreement scope source before →
      let compiled := ((computeArgs file kind scope args types).run start).1
      ArgsComputed p answers compiled.1 compiled.2 start before calls results
  | [], [], _, _, .nil, _, start, env, _ => by
    rw [computeArgs]
    exact ⟨env, RunPrefix.nil, keeps_refl start env, .nil⟩
  | value :: rest, type :: types, _, _, .cons first others, valuesLower, start, env, agrees => by
    let compiled := (compute file kind scope value type).run start
    let saved := (save value.position type compiled.1).run compiled.2
    obtain ⟨middle, firstRun, firstKeeps, stable⟩ :=
      compute_save compiled.1 p answers env _ _ value.position type start compiled.2
        (Lower.run_le _ _) (valuesLower List.mem_cons_self first start env agrees)
    have later := computeArgs_lower file p answers kind scope source others
      (fun mem run => valuesLower (List.mem_cons_of_mem _ mem) run) saved.2 middle (agrees.keep firstKeeps)
    obtain ⟨after, restRun, restKeeps, restValues⟩ := later
    rw [computeArgs]
    exact ⟨after, firstRun.then restRun,
      keeps_trans firstKeeps (keeps_at restKeeps (Nat.le_trans (Lower.run_le (compute file kind scope value type) start)
        (Lower.run_le (save value.position type compiled.1) compiled.2))),
      .cons (stable after restKeeps) restValues⟩
termination_by structural _ _ _ _ run _ _ _ _ => run

/-- Fields obey the same ordering and keep the names used by the result. -/
private theorem computeFields_lower (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (source : RuntimeEnv) :
    ∀ {fields types calls results}, Source.RunFields file answers source fields types calls results →
      ValuesLower file p answers kind scope source (fun value => ∃ name, (name, value) ∈ fields) →
      ∀ start before, ScopeAgreement scope source before →
      let compiled := ((computeFields file kind scope fields types).run start).1
      FieldsComputed p answers compiled.1 compiled.2 start before calls results
  | [], _, _, _, .nil, _, start, env, _ => by
    rw [computeFields]
    exact ⟨env, RunPrefix.nil, keeps_refl start env, .nil⟩
  | (name, value) :: rest, type :: types, _, _, .cons first others, valuesLower, start, env, agrees => by
    let compiled := (compute file kind scope value type).run start
    let saved := (save value.position type compiled.1).run compiled.2
    obtain ⟨middle, firstRun, firstKeeps, stable⟩ :=
      compute_save compiled.1 p answers env _ _ value.position type start compiled.2
        (Lower.run_le _ _) (valuesLower ⟨name, List.mem_cons_self⟩ first start env agrees)
    have later := computeFields_lower file p answers kind scope source others
      (fun ⟨name, mem⟩ run => valuesLower ⟨name, List.mem_cons_of_mem _ mem⟩ run) saved.2 middle (agrees.keep firstKeeps)
    obtain ⟨after, restRun, restKeeps, restValues⟩ := later
    rw [computeFields]
    exact ⟨after, firstRun.then restRun,
      keeps_trans firstKeeps (keeps_at restKeeps (Nat.le_trans
        (Lower.run_le (compute file kind scope value type) start)
        (Lower.run_le (save value.position type compiled.1) compiled.2))),
      .cons (stable after restKeeps) restValues⟩
termination_by structural _ _ _ _ run _ _ _ _ => run

private theorem computeArm_tag (file : File) (kind : String → RefKind) (scope : ValueScope)
    (subject : Name) (type : String) (arm : MatchArm Value) (start : Nat) :
    ((computeArm file kind scope subject type arm).run start).1.1 = arm.tag.text := by
  obtain ⟨tag, steps, result⟩ := arm
  cases steps <;> rw [computeArm] <;> rfl

/-- The arm selected after lowering is the lowering of the arm selected in
source, even when it follows other arms that introduce temporaries. -/
private theorem computeArms_find (file : File) (kind : String → RefKind) (scope : ValueScope)
    (subject : Name) (type tag : String) :
    ∀ (arms : List (MatchArm Value)) (start : Nat) {chosen : MatchArm Value},
    arms.find? (fun arm => arm.tag.text == tag) = some chosen →
    ∃ armStart,
      (((computeArms file kind scope subject type arms).run start).1.find? (·.1 == tag)) =
        some ((computeArm file kind scope subject type chosen).run armStart).1
  | [], _, _, selected => by simp at selected
  | arm :: rest, start, chosen, selected => by
    simp only [List.find?_cons] at selected
    rw [computeArms]
    change ∃ n,
      ((((computeArm file kind scope subject type arm).run start).1 ::
        ((computeArms file kind scope subject type rest).run
          ((computeArm file kind scope subject type arm).run start).2).1).find? (·.1 == tag)) =
        some ((computeArm file kind scope subject type chosen).run n).1
    simp only [List.find?_cons, computeArm_tag]
    split at selected
    · cases selected
      exact ⟨start, by simp [*]⟩
    · simpa [*] using computeArms_find file kind scope subject type tag rest
        ((computeArm file kind scope subject type arm).run start).2 selected

/-- A lowered match runs exactly the selected compiled arm. The only value the
arm gives to its enclosing expression is its result. -/
private theorem compute_match_runs (file : File) (p : Program) (kind : String → RefKind)
    (scope : ValueScope) (env : List (String × Result)) (answers : List Answer)
    (subject : Name) (arms : List (MatchArm Value)) (position : Position)
    (type tag : String) (fields : List (String × Result)) (chosen : MatchArm Value)
    (calls : List Call) (r : Result) (start : Nat)
    (subjectValue : EvalIR p env (scopedName file kind scope subject []) (.tag tag fields))
    (selected : arms.find? (fun arm => arm.tag.text == tag) = some chosen)
    (armRuns : ∀ n, let arm := ((computeArm file kind scope subject type chosen).run n).1
      RunsBodyIR p answers arm.2.2 env arm.2.1 calls r) :
    let compiled := ((compute file kind scope (.matchValue subject arms position) type).run start).1
    RunsBodyIR p answers compiled.value env compiled.steps calls r := by
  obtain ⟨armStart, selectedIR⟩ := computeArms_find file kind scope subject type tag arms start selected
  have ran := armRuns armStart
  rw [compute]
  let lowered := (computeArms file kind scope subject type arms).run start
  let name := (freshName.run lowered.2).1
  change RunsBodyIR p answers (.ref .local name type) env
    [.select name type (atOf position) (scopedName file kind scope subject []) lowered.1] calls r
  have result : EvalIR p ((name, r) :: env) (.ref .local name type) r :=
    .scoped (by simp) (by simp)
  simpa using RunsBodyIR.select subjectValue selectedIR ran (.nil result)

/-- A pure source match and its lowering give the same result when the
subject and the selected arm preserve their source values. The selected arm
evaluates in the original environment, and the lowered expression exposes only
the result it binds. -/
theorem compute_match_evaluates (file : File) (p : Program) (kind : String → RefKind)
    (scope : ValueScope) (env : List (String × Result)) (subject : Name)
    (arms : List (MatchArm Value)) (position : Position) (type : String) (r : Result) (start : Nat)
    (source : SourceEvaluates file true env (.matchValue subject arms position) type r)
    (localSubject : ∀ value, env.lookup subject.text = some value →
      EvalIR p env (scopedName file kind scope subject []) value)
    (globalSubject : ∀ decl value, env.lookup subject.text = none →
      file.values.find? (·.name.text == subject.text) = some decl →
      SourceEvaluates file true [] decl.value decl.type.text value →
      EvalIR p env (scopedName file kind scope subject []) value)
    (armCorrect : ∀ arm n result,
      SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type result →
      let compiled := ((computeArm file kind scope subject type arm).run n).1
      EvalBodyIR p env compiled.2.1 compiled.2.2 result) :
    let compiled := ((compute file kind scope (.matchValue subject arms position) type).run start).1
    EvalBodyIR p env compiled.steps compiled.value r := by
  have lowerSelected {tag : String} {fields : List (String × Result)}
      {chosen : MatchArm Value}
      (subjectValue : EvalIR p env (scopedName file kind scope subject []) (.tag tag fields))
      (selected : arms.find? (fun arm => arm.tag.text == tag) = some chosen)
      (armValue : SourceEvaluatesBody file true env (chosen.steps.getD []) chosen.result type r) :
      let compiled := ((compute file kind scope (.matchValue subject arms position) type).run start).1
      EvalBodyIR p env compiled.steps compiled.value r := by
    obtain ⟨armStart, selectedIR⟩ := computeArms_find file kind scope subject type tag arms start selected
    have evaluated := armCorrect chosen armStart r armValue
    rw [compute]
    let lowered := (computeArms file kind scope subject type arms).run start
    let name := (freshName.run lowered.2).1
    change EvalBodyIR p env
      [.select name type (atOf position) (scopedName file kind scope subject []) lowered.1]
      (.ref .local name type) r
    exact .select subjectValue selectedIR evaluated (.ret (.scoped (by simp) (by simp)))
  cases source with
  | matchLocal _ found selected body =>
    exact lowerSelected (localSubject _ found) selected body
  | matchGlobal _ missing found evaluation selected body =>
    exact lowerSelected (globalSubject _ _ missing found evaluation) selected body

private theorem compute_match_computes (file : File) (p : Program) (kind : String → RefKind)
    (scope : ValueScope) (env : RuntimeEnv) (answers : List Answer)
    (subject : Name) (arms : List (MatchArm Value)) (position : Position)
    (type tag : String) (fields : List (String × Result)) (chosen : MatchArm Value)
    (calls : List Call) (r : Result) (start : Nat)
    (subjectValue : EvalIR p env (scopedName file kind scope subject []) (.tag tag fields))
    (selected : arms.find? (fun arm => arm.tag.text == tag) = some chosen)
    (armRuns : ∀ n, let arm := ((computeArm file kind scope subject type chosen).run n).1
      RunsBodyIR p answers arm.2.2 env arm.2.1 calls r) :
    Computes p answers ((compute file kind scope (.matchValue subject arms position) type).run start).1
      start env calls r := by
  obtain ⟨armStart, selectedIR⟩ := computeArms_find file kind scope subject type tag arms start selected
  have ran := armRuns armStart
  rw [compute]
  let lowered := (computeArms file kind scope subject type arms).run start
  change Computes p answers
    ⟨[.select (temporary lowered.2) type (atOf position) (scopedName file kind scope subject []) lowered.1],
      .ref .local (temporary lowered.2) type⟩ start env calls r
  exact ⟨(temporary lowered.2, r) :: env, RunPrefix.select subjectValue selectedIR ran,
    keeps_fresh (Lower.run_le _ _) r, .scoped (by simp) (by simp)⟩

private theorem lower_platform_args (deps : Dependencies file p answers)
    (nonGlobal : ∀ name, kind name ≠ .value) (agrees : ScopeAgreement scope source env) :
    ∀ {args values}, Source.ReadArgs file answers source args values →
      EvalAllIR p env (args.map (platformArgument file kind scope)) values
  | _, _, .nil => .nil
  | _, _, .cons read part rest =>
    .cons (scopedName_project file kind scope _ _ (readName_lower deps nonGlobal agrees read) part)
      (lower_platform_args deps nonGlobal agrees rest)
termination_by structural _ _ run => run

private theorem compute_binary_computes (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (left right : Value) (op : OpSym)
    (type : String) (start : Nat) (env : RuntimeEnv) (aCalls bCalls : List Call) (a b r : Result)
    (leftRun : Computes p answers ((compute file kind scope left type).run start).1 start env aCalls a)
    (rightRun : ∀ {mid startRight}, Keeps start env mid →
      Computes p answers ((compute file kind scope right type).run startRight).1 startRight mid bCalls b)
    (combine : ∀ {after l rExpr}, EvalIR p after l a → EvalIR p after rExpr b →
      EvalIR p after (.call type op.op (if isStored file type then .primitive else .defined) l rExpr) r) :
    Computes p answers ((compute file kind scope (.binary op left right) type).run start).1
      start env (aCalls ++ bCalls) r := by
  let aCode := (compute file kind scope left type).run start
  let aSaved := (save left.position type aCode.1).run aCode.2
  obtain ⟨middle, aRun, aKeep, aRead⟩ := compute_save aCode.1 p answers env aCalls a
    left.position type start aCode.2 (Lower.run_le _ _) leftRun
  let bCode := (compute file kind scope right type).run aSaved.2
  let bSaved := (save right.position type bCode.1).run bCode.2
  obtain ⟨after, bRun, bKeep, bRead⟩ := compute_save bCode.1 p answers middle bCalls b
    right.position type aSaved.2 bCode.2 (Lower.run_le _ _) (rightRun aKeep)
  rw [compute]
  exact ⟨after, aRun.then bRun, keeps_trans aKeep (keeps_at bKeep
      (Nat.le_trans (Lower.run_le (compute file kind scope left type) start)
        (Lower.run_le (save left.position type aCode.1) aCode.2))),
    combine (aRead after bKeep) (bRead after (keeps_refl bSaved.2 after))⟩

mutual
private theorem compute_value_lower (deps : Dependencies file p answers)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source : RuntimeEnv} {value : Value} {type calls result},
      Source.RunValue file answers source value type calls result →
      ∀ (scope : ValueScope) (env : RuntimeEnv) (start : Nat), ScopeAgreement scope source env →
      Computes p answers ((compute file kind scope value type).run start).1 start env calls result
  | _, .number .., _, _, _, .number, _, _, _, _ => by
    rw [compute]
    exact computes_value .number
  | _, .text .., _, _, _, .text, _, _, _, _ => by
    rw [compute]
    exact computes_value .text
  | _, .parts fields _, _, _, _, .parts partsRun, scope, env, start, agrees => by
    obtain ⟨after, run, keeps, fieldsEval⟩ :=
      computeFields_lower file p answers kind scope _ partsRun (by
        intro value _ _ _ mem executed start before agree
        obtain ⟨name, found⟩ := mem
        have fieldSize := List.sizeOf_lt_of_mem found
        have smaller : sizeOf value < sizeOf fields := by
          change 1 + sizeOf name + sizeOf value < sizeOf fields at fieldSize
          omega
        exact compute_value_lower deps kind nonGlobal executed scope before start agree)
        start env agrees
    rw [compute]
    exact ⟨after, run, keeps, .parts fieldsEval⟩
  | _, .tag tag fields, _, _, _, .tag partsRun, scope, env, start, agrees => by
    obtain ⟨after, run, keeps, fieldsEval⟩ :=
      computeFields_lower file p answers kind scope _ partsRun (by
        intro value _ _ _ mem executed start before agree
        obtain ⟨name, found⟩ := mem
        have fieldSize := List.sizeOf_lt_of_mem found
        have smaller : sizeOf value < sizeOf fields := by
          change 1 + sizeOf name + sizeOf value < sizeOf fields at fieldSize
          omega
        exact compute_value_lower deps kind nonGlobal executed scope before start agree)
        start env agrees
    rw [compute]
    exact ⟨after, run, keeps, .tag fieldsEval⟩
  | _, .path head [], type, _, _, .tagAlone choice, _, _, _, _ => by
    rw [compute]
    simp only [List.isEmpty_nil, choice, Option.isSome_some, Bool.and_self, ↓reduceIte]
    exact computes_value (.tag .nil)
  | _, .path head parts, type, _, _, .path nameValue read projection, scope, env, start, agrees => by
    have isTag : (parts.isEmpty && (choiceOf? file type head.text).isSome) = false := by
      cases parts with
      | nil => simp [nameValue rfl]
      | cons => simp
    rw [compute]
    simp only [isTag, Bool.false_eq_true, ↓reduceIte]
    exact computes_value (scopedName_project file kind scope head parts
      (readName_lower deps nonGlobal agrees read) projection)
  | _, .binary op left right, type, _, _, .primitive (decl := decl) found stored leftRun rightRun, scope, env, start, agrees =>
    compute_binary_computes file p answers kind scope left right op type start env _ _ _ _ _
      (compute_value_lower deps kind nonGlobal leftRun scope env start agrees)
      (fun keep => compute_value_lower deps kind nonGlobal rightRun scope _ _ (agrees.keep keep))
      (fun a b => by
        have primitive : isStored file type = true := by
          unfold isStored; rw [found]
          obtain ⟨name, body⟩ := decl
          simp only at stored
          subst body
          rfl
        simp only [primitive, ↓reduceIte]
        exact .primitive a b)
  | _, .binary op left right, type, _, _, .defined found leftRun rightRun inner, scope, env, start, agrees =>
    compute_binary_computes file p answers kind scope left right op type start env _ _ _ _ _
      (compute_value_lower deps kind nonGlobal leftRun scope env start agrees)
      (fun keep => compute_value_lower deps kind nonGlobal rightRun scope _ _ (agrees.keep keep))
      (fun a b => by
        obtain ⟨notStored, expr, operation, result⟩ := deps.definedValue found inner
        simp only [notStored, Bool.false_eq_true, ↓reduceIte]
        exact .defined operation a b result)
  | _, .list items _, _, _, _, .list itemRuns, scope, env, start, agrees => by
    obtain ⟨after, run, keeps, argsEval⟩ :=
      computeArgs_lower file p answers kind scope _ itemRuns (by
        intro value _ _ _ mem executed start before agree
        have smaller := List.sizeOf_lt_of_mem mem
        exact compute_value_lower deps kind nonGlobal executed scope before start agree)
        start env agrees
    rw [compute]
    exact ⟨after, run, keeps, .list argsEval⟩
  | _, .call name args, type, _, _, .call (f := fn) found argRuns body, scope, env, start, agrees => by
    have types : file.paramTypes name.text = fn.params.map (·.type.text) := by
      simp [File.paramTypes, found]
    obtain ⟨after, run, keeps, argsEval⟩ :=
      computeArgs_lower file p answers kind scope _ argRuns (by
        intro value _ _ _ mem executed start before agree
        have smaller := List.sizeOf_lt_of_mem mem
        exact compute_value_lower deps kind nonGlobal executed scope before start agree)
        start env agrees
    obtain ⟨target, lookup, evaluation⟩ := deps.pureFunction found body
    rw [compute, types]
    exact ⟨after, run, keeps, .apply lookup argsEval evaluation⟩
  | _, .method target name args receiver, type, _, _, .method (f := fn) found _ recvRun argRuns body,
      scope, env, start, agrees => by
    let key := methodKey receiver name.text
    let recvCode := (compute file kind scope target receiver).run start
    let saved := (save target.position receiver recvCode.1).run recvCode.2
    obtain ⟨middle, recvPrefix, recvKeeps, recvStable⟩ :=
      compute_save recvCode.1 p answers env _ _ target.position receiver start recvCode.2
        (Lower.run_le _ _) (compute_value_lower deps kind nonGlobal recvRun scope env start agrees)
    have types : (file.paramTypes key).drop 1 = (fn.params.drop 1).map (·.type.text) := by
      simp [key, File.paramTypes, found]
    obtain ⟨after, argPrefix, argKeeps, argsEval⟩ :=
      computeArgs_lower file p answers kind scope _ argRuns (by
        intro value _ _ _ mem executed start before agree
        have smaller := List.sizeOf_lt_of_mem mem
        exact compute_value_lower deps kind nonGlobal executed scope before start agree)
        saved.2 middle (agrees.keep recvKeeps)
    obtain ⟨lowered, lookup, result⟩ := deps.pureFunction found body
    rw [compute]
    change _
    simp only [show methodKey receiver name.text = key from rfl, types]
    exact ⟨after, recvPrefix.then argPrefix, keeps_trans recvKeeps (keeps_at argKeeps
        (Nat.le_trans (Lower.run_le (compute file kind scope target receiver) start)
          (Lower.run_le (save target.position receiver recvCode.1) recvCode.2))),
      .apply lookup (.cons (recvStable after argKeeps) argsEval) result⟩
  | _, .matchValue subject arms position, type, _, _, .matchValue (arm := chosen) read selected body,
      scope, env, start, agrees => by
    have named := readName_lower deps nonGlobal agrees read
    refine compute_match_computes file p kind scope env answers subject arms position type _ _ _
      _ _ start (scopedName_project file kind scope subject [] named rfl) selected ?_
    intro armStart
    have armSize := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some selected)
    obtain ⟨tag, steps, ret⟩ := chosen
    have smaller : sizeOf ret + sizeOf (steps.getD []) < sizeOf arms := by
      apply Nat.lt_of_lt_of_le _ (Nat.le_of_lt armSize)
      cases steps <;> simp <;> omega
    have armAgrees := agrees.select file subject tag
    cases steps with
    | none =>
      have smallerRet : sizeOf ret < sizeOf arms := by omega
      rw [computeArm]
      exact (compute_value_lower deps kind nonGlobal
        (by cases body with | ret sourceValue => exact sourceValue)
        (scope.select file subject tag) env armStart armAgrees).run
    | some steps =>
      have smallerBody : sizeOf ret + sizeOf steps < sizeOf arms := smaller
      rw [computeArm]
      exact compute_body_lower deps kind nonGlobal body (scope.select file subject tag) env armStart armAgrees
termination_by _ value _ _ _ _ _ _ _ _ => sizeOf value
decreasing_by all_goals simp_wf <;> omega

private theorem compute_body_lower (deps : Dependencies file p answers)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source : RuntimeEnv} {steps : List Buttermilk.Step} {ret type calls result},
      Source.RunBody file answers source steps ret type calls result →
      ∀ (scope : ValueScope) (env : RuntimeEnv) (start : Nat), ScopeAgreement scope source env →
      let code := ((computeBody file kind scope ret type steps).run start).1
      RunsBodyIR p answers code.value env code.steps calls result
  | _, [], _, _, _, _, .ret value, scope, env, start, agrees => by
    rw [computeBody]
    exact (compute_value_lower deps kind nonGlobal value scope env start agrees).run
  | _, .bind name t value :: rest, ret, type, _, _, .bind (bound := bound) nameOk first tail, scope, env, start, agrees => by
    let valueCode := (compute file kind scope value t.text).run start
    obtain ⟨middle, run, keeps, evaluated⟩ :=
      compute_value_lower deps kind nonGlobal first scope env start agrees
    have next := (agrees.keep keeps).bind (value := bound) (type := t.text) (sourceName_protected nameOk)
    have remaining := compute_body_lower deps kind nonGlobal tail
      (scope.bind name.text t.text) _ valueCode.2 next
    rw [computeBody]
    exact run.run (.bind evaluated remaining)
  | _, .call contract operation args :: steps, ret, type, _, _, .call inputs rest, scope, env, start, agrees => by
    rw [computeBody]
    exact .call (lower_platform_args deps nonGlobal agrees inputs)
      (compute_body_lower deps kind nonGlobal rest scope env start agrees)
  | _, .ask name t contract operation args :: steps, ret, type, _, _, .ask nameOk inputs answer rest,
      scope, env, start, agrees => by
    have safe : Protected 0 name.text := by
      rcases nameOk with discarded | legal
      · rw [discarded]
        exact discardedName_protected
      · exact sourceName_protected legal
    rw [computeBody]
    exact .ask (lower_platform_args deps nonGlobal agrees inputs) answer
      (compute_body_lower deps kind nonGlobal rest (scope.bind name.text t.text) _ start (agrees.bind safe))
termination_by _ steps ret _ _ _ _ _ _ _ _ => sizeOf ret + sizeOf steps
decreasing_by all_goals simp_wf <;> omega
end

/-- Lower a function containing matches into ordered IR steps. -/
def lowerMatchFunction (file : File) (f : FnDecl) : Function :=
  let kind := fnKind (f.params.map (·.name.text))
  let result := (computeBody file kind { values := f.scope } f.returnValue f.result.text f.steps).run 0
  { lowerFn file f with steps := result.1.steps, returnValue := result.1.value }

/-- Lowering a body composes every nested evaluation in source order, assuming
its global values, defined operations, and called functions agree with the IR. -/
private theorem lowerMatchFunction_runs (deps : Dependencies file p answers)
    (f : FnDecl) (source : RuntimeEnv) (calls : List Call) (result : Result)
    (agrees : ScopeAgreement { values := f.scope } source source)
    (run : Source.RunBody file answers source f.steps f.returnValue f.result.text calls result) :
    let lowered := lowerMatchFunction file f
    RunsBodyIR p answers lowered.returnValue source lowered.steps calls result := by
  unfold lowerMatchFunction
  exact compute_body_lower deps (fnKind (f.params.map (fun param : ParamDecl => param.name.text)))
    (fun name => by unfold fnKind; split <;> simp) run _ source 0 agrees

mutual
private def containsMatch : Value → Bool
  | .matchValue .. => true
  | .parts fields _ | .tag _ fields => fieldsContainMatch fields
  | .binary _ left right => containsMatch left || containsMatch right
  | .list args _ | .call _ args => argsContainMatch args
  | .method target _ args _ => containsMatch target || argsContainMatch args
  | _ => false

private def argsContainMatch : List Value → Bool
  | [] => false
  | value :: rest => containsMatch value || argsContainMatch rest

private def fieldsContainMatch : List (Name × Value) → Bool
  | [] => false
  | (_, value) :: rest => containsMatch value || fieldsContainMatch rest
end

private def stepsContainMatch : List Buttermilk.Step → Bool
  | [] => false
  | .bind _ _ value :: steps => containsMatch value || stepsContainMatch steps
  | .call .. :: steps | .ask .. :: steps => stepsContainMatch steps

/-- Lower functions containing matches through ordered IR steps. Match-free
declarations still use the usual lowering. -/
def lowerSource (source : String) (file : File) : Program :=
  { lower source file with functions := file.fns.map (fun f =>
      if stepsContainMatch f.steps || containsMatch f.returnValue then lowerMatchFunction file f
      else lowerFn file f) }

mutual
private theorem fitsContainsNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {v : Value} {type : String}, Fits file test env v type → containsMatch v = false
  | _, _, .number .. | _, _, .text .. | _, _, .path .. | _, _, .tagAlone .. => rfl
  | _, _, .parts _ _ _ h | _, _, .tag _ _ _ h => fieldsFitContainNoMatch h
  | _, _, .binary _ _ left right =>
    by simp [containsMatch, fitsContainsNoMatch left, fitsContainsNoMatch right]
  | _, _, .list _ _ _ h _ => itemsFitContainNoMatch h
  | _, _, .call _ _ _ h => argsFitContainNoMatch h
  | _, _, .method _ _ _ _ _ _ _ recv args =>
    by simp [containsMatch, fitsContainsNoMatch recv, argsFitContainNoMatch args]
termination_by structural _ _ h => h

private theorem itemsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {values : List Value} {type : String}, FitsItems file test env values type → argsContainMatch values = false
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [argsContainMatch, fitsContainsNoMatch h, itemsFitContainNoMatch rest]
termination_by structural _ _ h => h

private theorem argsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {values : List Value} {params : List ParamDecl}, FitsArgs file test env values params → argsContainMatch values = false
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [argsContainMatch, fitsContainsNoMatch h, argsFitContainNoMatch rest]
termination_by structural _ _ h => h

private theorem fieldsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {fields : List (Name × Value)} {parts : List PartDecl},
    FitsParts file test env fields parts → fieldsContainMatch fields = false
  | _, _, .nil => rfl
  | _, _, .cons _ h rest => by simp [fieldsContainMatch, fitsContainsNoMatch h, fieldsFitContainNoMatch rest]
termination_by structural _ _ h => h
end

private theorem validStepsContainNoMatch (file : File) (needs : List String) (result : String)
    (returnValue : Value) : ∀ env steps, ValidSteps file needs result returnValue env steps →
      (stepsContainMatch steps || containsMatch returnValue) = false
  | _, [], h => fitsContainsNoMatch h
  | env, .bind name type value :: steps, h => by
    have rest := validStepsContainNoMatch file needs result returnValue ((name.text, type.text) :: env) steps h.2.2.2.2.2
    simpa [stepsContainMatch, fitsContainsNoMatch h.2.2.2.2.1] using rest
  | env, .call _ _ _ :: steps, h => validStepsContainNoMatch file needs result returnValue env steps h.2.2.2.2
  | env, .ask name type _ _ _ :: steps, h =>
    validStepsContainNoMatch file needs result returnValue (askScope env name.text type.text) steps h.2.2.2.2.2.2.2

/-- The checked programs accepted before match typing is enabled retain exactly
their existing IR. -/
theorem lowerSource_eq_lower (source : String) (file : File) (valid : Valid file) :
    lowerSource source file = lower source file := by
  unfold lowerSource
  suffices file.fns.map (fun f =>
      if stepsContainMatch f.steps || containsMatch f.returnValue then lowerMatchFunction file f
      else lowerFn file f) = (lower source file).functions by
    rw [this]
  simp only [lower]
  apply List.map_congr_left
  intro f member
  have fn := valid.2.2.2.2.2.2.2.2.1 f member
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, steps⟩ := fn
  simp [validStepsContainNoMatch file (f.needs.map (·.text)) f.result.text f.returnValue f.scope f.steps steps]

end Buttermilk.IR
