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

private theorem defaultBranchStepsSize (steps : Option (List Buttermilk.Step)) :
    sizeOf (steps.getD []) ≤ sizeOf steps := by
  cases steps <;> simp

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
  | .decimal text _, type => pure ⟨[], .decimal (decimalBits text) type⟩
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
  | .range left right position, type => do
    let item := (file.rangeItem? type).getD ""
    let a ← save left.position item (← compute file kind scope left item)
    let b ← save right.position item (← compute file kind scope right item)
    pure ⟨a.steps ++ b.steps, .range type (atOf position) a.value b.value⟩
  | .binary op left right, type => do
    let a ← save left.position type (← compute file kind scope left type)
    let b ← save right.position type (← compute file kind scope right type)
    pure ⟨a.steps ++ b.steps,
      .call type op.op (opKind file type op.op) a.value b.value⟩
  | .call name arguments, type => do
    let (steps, arguments) ← computeArgs file kind scope arguments (file.paramTypes name.text)
    pure ⟨steps, .apply name.text arguments (callType file name.text type)⟩
  | .list items _, type => do
    let itemType := (file.listItem? type).getD ""
    let (steps, items) ← computeArgs file kind scope items (List.replicate items.length itemType)
    pure ⟨steps, .list type items⟩
  | .listAppend target item _ receiver, type => do
    let itemType := (file.listItem? receiver).getD ""
    let a ← save target.position receiver (← compute file kind scope target receiver)
    let b ← save item.position itemType (← compute file kind scope item itemType)
    pure ⟨a.steps ++ b.steps, .listAppend type a.value b.value⟩
  | .method target name arguments receiver, type => do
    let key := methodKey receiver name.text
    let recv ← save target.position receiver (← compute file kind scope target receiver)
    let (steps, arguments) ← computeArgs file kind scope arguments ((file.paramTypes key).drop 1)
    pure ⟨recv.steps ++ steps, .apply key (recv.value :: arguments) type⟩
  | .forValue item collection collectionType accumulator initial ⟨steps, result⟩ position, type => do
    let values ← save collection.position collectionType (← compute file kind scope collection collectionType)
    let seed ← save initial.position type (← compute file kind scope initial type)
    let itemType := (file.iterationItem? collectionType).getD ""
    let bodyScope := (scope.bind item.text itemType).bind accumulator.text type
    let body ← computeBody file kind bodyScope result type (steps.getD [])
    let name ← freshName
    pure ⟨values.steps ++ seed.steps ++
      [.fold name type (atOf position) values.value item.text itemType accumulator.text seed.value body.steps body.value],
      .ref .local name type⟩
  | .ifValue op left right operandType ⟨yesSteps, yesValue⟩ ⟨noSteps, noValue⟩ position, type => do
    let a ← save left.position operandType (← compute file kind scope left operandType)
    let b ← save right.position operandType (← compute file kind scope right operandType)
    let yes ← computeBody file kind scope yesValue type (yesSteps.getD [])
    let no ← computeBody file kind scope noValue type (noSteps.getD [])
    let name ← freshName
    pure ⟨a.steps ++ b.steps ++
      [.select name type (atOf position) (.comparison op.op a.value b.value)
        [("holds", (yes.steps, yes.value)), ("fails", (no.steps, no.value))]], .ref .local name type⟩
  | .convert target value, _ => do
    let inner ← compute file kind scope value (file.storedPrimitive target.text)
    pure ⟨inner.steps, .convert target.text inner.value⟩
  | .matchCall .., type => pure ⟨[], .ref .value "" type⟩
  | .matchValue subject _ arms position, type => do
    let arms ← computeArms file kind scope subject type arms
    let name ← freshName
    pure ⟨[.select name type (atOf position) (scopedName file kind scope subject []) arms],
      .ref .local name type⟩
termination_by value _ => sizeOf value
decreasing_by
  all_goals
    simp_wf
    first | omega | have smaller := defaultBranchStepsSize steps; omega
                | have smaller := defaultBranchStepsSize yesSteps; omega
                | have smaller := defaultBranchStepsSize noSteps; omega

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
  | number | decimal | text => cases partValue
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
private theorem params_length {params : List ParamDecl} (argRun : Source.RunArgs file answers depth env args (params.map (·.type.text)) calls values) :
    params.length = values.length := by simpa using Source.RunArgs.resultLength argRun

private theorem method_length (nonEmpty : params ≠ ([] : List ParamDecl))
    (argRun : Source.RunArgs file answers depth env args ((params.drop 1).map (·.type.text)) calls values) :
    params.length = (recv :: values).length := by
  have dropped := params_length argRun
  rw [List.length_drop] at dropped
  have positive := List.length_pos_iff.mpr nonEmpty
  simp only [List.length_cons]
  omega

private structure Dependencies (file : File) (p : Program) (answers : List Answer) (depth : Nat) where
  isLong : ∀ type, p.isLong type = file.isLong type
  globalValue : ∀ {decl : Buttermilk.ValueDecl} {key type : String} {env : RuntimeEnv} {r : Result} {below},
    below < depth → file.values.find? (·.name.text == key) = some decl →
    Source.RunValue file answers below [] decl.value decl.type.text [] r →
    EvalIR p env (.ref .value key type) r
  definedValue : ∀ {type op l r body a b result below},
    below < depth → file.definedOp? type op = some (l, r, body) →
    Source.RunValue file answers below [(l.text, a), (r.text, b)] body type [] result →
    isStored file type = false ∧
    ∃ expr, p.definedOp? type op = some (l.text, r.text, expr) ∧
      EvalIR p [(l.text, a), (r.text, b)] expr result
  pureFunction : ∀ {key f args result below},
    below < depth → file.fnNamed? key = some f → f.params.length = args.length →
    Source.RunBody file answers below (bindParams f.params args) f.steps f.returnValue f.result.text [] result →
    ∃ fn, p.functions.find? (·.name == key) = some fn ∧
      EvalBodyIR p (bindNames fn.params args) fn.steps fn.returnValue result

private theorem readName_lower (deps : Dependencies file p answers depth)
    (nonGlobal : ∀ name, kind name ≠ .value) (agrees : ScopeAgreement scope source env)
    (read : Source.ReadName file answers depth source head result) :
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
      exact deps.globalValue (Nat.lt_succ_self _) declaration value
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

private def ValuesLower (file : File) (p : Program) (answers : List Answer) (depth : Nat)
    (kind : String → RefKind) (scope : ValueScope) (source : RuntimeEnv) (allowed : Value → Prop) : Prop :=
  ∀ {value type calls r}, allowed value → Source.RunValue file answers depth source value type calls r →
    ∀ start before, ScopeAgreement scope source before →
      Computes p answers ((compute file kind scope value type).run start).1 start before calls r

/-- Each argument runs before the next one. A later argument can allocate
temporaries, but it cannot overwrite the result saved for an earlier argument. -/
private theorem computeArgs_lower (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (source : RuntimeEnv) :
    ∀ {args types calls results}, Source.RunArgs file answers depth source args types calls results →
      ValuesLower file p answers depth kind scope source (· ∈ args) →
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
    ∀ {fields types calls results}, Source.RunFields file answers depth source fields types calls results →
      ValuesLower file p answers depth kind scope source (fun value => ∃ name, (name, value) ∈ fields) →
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
    let compiled := ((compute file kind scope (.matchValue subject [] arms position) type).run start).1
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
    (source : SourceEvaluates file true env (.matchValue subject [] arms position) type r)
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
    let compiled := ((compute file kind scope (.matchValue subject [] arms position) type).run start).1
    EvalBodyIR p env compiled.steps compiled.value r := by
  have lowerSelected {tag : String} {fields : List (String × Result)}
      {chosen : MatchArm Value}
      (subjectValue : EvalIR p env (scopedName file kind scope subject []) (.tag tag fields))
      (selected : arms.find? (fun arm => arm.tag.text == tag) = some chosen)
      (armValue : SourceEvaluatesBody file true env (chosen.steps.getD []) chosen.result type r) :
      let compiled := ((compute file kind scope (.matchValue subject [] arms position) type).run start).1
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
    Computes p answers ((compute file kind scope (.matchValue subject [] arms position) type).run start).1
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

private theorem lower_platform_args (deps : Dependencies file p answers depth)
    (nonGlobal : ∀ name, kind name ≠ .value) (agrees : ScopeAgreement scope source env) :
    ∀ {args values}, Source.ReadArgs file answers depth source args values →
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
      EvalIR p after (.call type op.op (opKind file type op.op) l rExpr) r) :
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

private theorem compute_range_computes (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (left right : Value) (position : Position)
    (type item : String) (start : Nat) (env : RuntimeEnv) (aCalls bCalls : List Call) (a b r : Result)
    (leftRun : Computes p answers ((compute file kind scope left item).run start).1 start env aCalls a)
    (rightRun : ∀ {mid startRight}, Keeps start env mid →
      Computes p answers ((compute file kind scope right item).run startRight).1 startRight mid bCalls b)
    (combine : ∀ {after l rExpr}, EvalIR p after l a → EvalIR p after rExpr b →
      EvalIR p after (.range type (atOf position) l rExpr) r)
    (endpoint : (file.rangeItem? type).getD "" = item) :
    Computes p answers ((compute file kind scope (.range left right position) type).run start).1
      start env (aCalls ++ bCalls) r := by
  let aCode := (compute file kind scope left item).run start
  let aSaved := (save left.position item aCode.1).run aCode.2
  obtain ⟨middle, aRun, aKeep, aRead⟩ := compute_save aCode.1 p answers env aCalls a
    left.position item start aCode.2 (Lower.run_le _ _) leftRun
  let bCode := (compute file kind scope right item).run aSaved.2
  let bSaved := (save right.position item bCode.1).run bCode.2
  obtain ⟨after, bRun, bKeep, bRead⟩ := compute_save bCode.1 p answers middle bCalls b
    right.position item aSaved.2 bCode.2 (Lower.run_le _ _) (rightRun aKeep)
  rw [compute, endpoint]
  exact ⟨after, aRun.then bRun, keeps_trans aKeep (keeps_at bKeep
      (Nat.le_trans (Lower.run_le (compute file kind scope left item) start)
        (Lower.run_le (save left.position item aCode.1) aCode.2))),
    combine (aRead after bKeep) (bRead after (keeps_refl bSaved.2 after))⟩

private theorem compute_append_computes (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (left right : Value) (methodName : Name)
    (type receiver item : String) (start : Nat) (env : RuntimeEnv) (aCalls bCalls : List Call) (a b r : Result)
    (leftRun : Computes p answers ((compute file kind scope left receiver).run start).1 start env aCalls a)
    (rightRun : ∀ {mid startRight}, Keeps start env mid →
      Computes p answers ((compute file kind scope right item).run startRight).1 startRight mid bCalls b)
    (combine : ∀ {after l rExpr}, EvalIR p after l a → EvalIR p after rExpr b →
      EvalIR p after (.listAppend type l rExpr) r)
    (endpoint : (file.listItem? receiver).getD "" = item) :
    Computes p answers ((compute file kind scope (.listAppend left right methodName receiver) type).run start).1
      start env (aCalls ++ bCalls) r := by
  let aCode := (compute file kind scope left receiver).run start
  let aSaved := (save left.position receiver aCode.1).run aCode.2
  obtain ⟨middle, aRun, aKeep, aRead⟩ := compute_save aCode.1 p answers env aCalls a
    left.position receiver start aCode.2 (Lower.run_le _ _) leftRun
  let bCode := (compute file kind scope right item).run aSaved.2
  let bSaved := (save right.position item bCode.1).run bCode.2
  obtain ⟨after, bRun, bKeep, bRead⟩ := compute_save bCode.1 p answers middle bCalls b
    right.position item aSaved.2 bCode.2 (Lower.run_le _ _) (rightRun aKeep)
  rw [compute, endpoint]
  exact ⟨after, aRun.then bRun, keeps_trans aKeep (keeps_at bKeep
      (Nat.le_trans (Lower.run_le (compute file kind scope left receiver) start)
        (Lower.run_le (save left.position receiver aCode.1) aCode.2))),
    combine (aRead after bKeep) (bRead after (keeps_refl bSaved.2 after))⟩

private theorem compute_if_computes (file : File) (p : Program) (answers : List Answer)
    (kind : String → RefKind) (scope : ValueScope) (left right : Value) (op : OpSym)
    (operandType type : String) (yesSteps noSteps : Option (List Buttermilk.Step)) (yes no : Value)
    (position : Position) (start : Nat) (env : RuntimeEnv) (leftCalls rightCalls branchCalls : List Call)
    (a b : Result) (r : Result)
    (leftRun : Computes p answers ((compute file kind scope left operandType).run start).1 start env leftCalls a)
    (rightRun : ∀ {mid n}, Keeps start env mid →
      Computes p answers ((compute file kind scope right operandType).run n).1 n mid rightCalls b)
    (yesRuns : ∀ {mid n}, Keeps start env mid → op.op.test a b = true →
      let code := ((computeBody file kind scope yes type (yesSteps.getD [])).run n).1
      RunsBodyIR p answers code.value mid code.steps branchCalls r)
    (noRuns : ∀ {mid n}, Keeps start env mid → op.op.test a b = false →
      let code := ((computeBody file kind scope no type (noSteps.getD [])).run n).1
      RunsBodyIR p answers code.value mid code.steps branchCalls r) :
    Computes p answers
      ((compute file kind scope (.ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ position) type).run start).1
      start env (leftCalls ++ rightCalls ++ branchCalls) r := by
  let aCode := (compute file kind scope left operandType).run start
  let aSaved := (save left.position operandType aCode.1).run aCode.2
  obtain ⟨mid, leftPrefix, leftKeeps, leftStable⟩ :=
    compute_save aCode.1 p answers env leftCalls a left.position operandType
      start aCode.2 (Lower.run_le _ _) leftRun
  let bCode := (compute file kind scope right operandType).run aSaved.2
  let bSaved := (save right.position operandType bCode.1).run bCode.2
  obtain ⟨after, rightPrefix, rightKeeps, rightStable⟩ :=
    compute_save bCode.1 p answers mid rightCalls b right.position operandType
      aSaved.2 bCode.2 (Lower.run_le _ _) (rightRun leftKeeps)
  have afterLeft : start ≤ aSaved.2 :=
    Nat.le_trans (Lower.run_le _ _) (Lower.run_le (save left.position operandType aCode.1) aCode.2)
  have retained := keeps_trans leftKeeps (keeps_at rightKeeps afterLeft)
  let yesCode := (computeBody file kind scope yes type (yesSteps.getD [])).run bSaved.2
  let noCode := (computeBody file kind scope no type (noSteps.getD [])).run yesCode.2
  have afterRight : aSaved.2 ≤ bSaved.2 :=
    Nat.le_trans (Lower.run_le _ _) (Lower.run_le (save right.position operandType bCode.1) bCode.2)
  have afterBranches : start ≤ noCode.2 :=
    Nat.le_trans (Nat.le_trans afterLeft afterRight)
      (Nat.le_trans (Lower.run_le (computeBody file kind scope yes type (yesSteps.getD [])) bSaved.2)
        (Lower.run_le (computeBody file kind scope no type (noSteps.getD [])) yesCode.2))
  have subject : EvalIR p after (.comparison op.op aSaved.1.value bSaved.1.value)
      (.tag (conditionTag op.op a b) []) :=
    .comparison (leftStable after rightKeeps) (rightStable after (keeps_refl bSaved.2 after))
  have branchPrefix : RunPrefix p answers
      [.select (temporary noCode.2) type (atOf position) (.comparison op.op aSaved.1.value bSaved.1.value)
        [("holds", (yesCode.1.steps, yesCode.1.value)), ("fails", (noCode.1.steps, noCode.1.value))]]
      after ((temporary noCode.2, r) :: after) branchCalls := by
    cases decision : op.op.test a b
    · exact .select (arm := ("fails", noCode.1.steps, noCode.1.value)) subject
        (by simp [conditionTag, decision]) (noRuns retained decision)
    · exact .select (arm := ("holds", yesCode.1.steps, yesCode.1.value)) subject
        (by simp [conditionTag, decision]) (yesRuns retained decision)
  rw [compute]
  exact ⟨_, (leftPrefix.then rightPrefix).then branchPrefix,
    keeps_trans retained (keeps_fresh afterBranches r), .scoped (by simp) (by
      change ((temporary noCode.2, r) :: after).lookup (temporary noCode.2) = some r
      simp)⟩

private theorem lowersIterations
    (lowerBody : ∀ {value state calls result},
      Source.RunBody file answers depth ((accumulator, state) :: (item, value) :: source)
        (body.steps.getD []) body.result type calls result →
      RunsBodyIR p answers stepValue ((accumulator, state) :: (item, value) :: target) steps calls result) :
    ∀ {cursor state calls result}, Source.RunFor file answers depth source item accumulator body type cursor state calls result →
      RunsFoldIR p answers target item accumulator steps stepValue cursor state calls result
  | _, _, _, _, .done done => .done done
  | _, _, _, _, .next advancing first more => .next advancing (lowerBody first) (lowersIterations lowerBody more)
termination_by structural _ _ _ _ proof => proof

mutual
private theorem compute_value_lower (deps : Dependencies file p answers depth)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source : RuntimeEnv} {value : Value} {type calls result},
      Source.RunValue file answers depth source value type calls result →
      ∀ (scope : ValueScope) (env : RuntimeEnv) (start : Nat), ScopeAgreement scope source env →
      Computes p answers ((compute file kind scope value type).run start).1 start env calls result
  | _, .number .., _, _, _, .number, _, _, _, _ => by
    rw [compute]
    exact computes_value .number
  | _, .decimal .., _, _, _, .decimal, _, _, _, _ => by
    rw [compute]
    exact computes_value .decimal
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
  | _, .range left right position, type, _, _, .range endpoint ordered first last, scope, env, start, agrees =>
    compute_range_computes file p answers kind scope left right position type _ start env _ _ _ _ _
      (compute_value_lower deps kind nonGlobal first scope env start agrees)
      (fun keep => compute_value_lower deps kind nonGlobal last scope _ _ (agrees.keep keep))
      (fun a b => .range ordered a b) (by simp [endpoint])
  | _, .binary op left right, type, _, _, .primitive (decl := decl) found stored leftRun rightRun allowed, scope, env, start, agrees =>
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
        simp only [opKind, primitive, ↓reduceIte]
        rw [← deps.isLong type]
        exact .primitive a b allowed)
  | _, .binary op left right, type, _, _, .defined found leftRun rightRun inner, scope, env, start, agrees =>
    compute_binary_computes file p answers kind scope left right op type start env _ _ _ _ _
      (compute_value_lower deps kind nonGlobal leftRun scope env start agrees)
      (fun keep => compute_value_lower deps kind nonGlobal rightRun scope _ _ (agrees.keep keep))
      (fun a b => by
        obtain ⟨notStored, expr, operation, result⟩ := deps.definedValue (Nat.lt_succ_self _) found inner
        simp only [opKind, notStored, found, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
        exact .defined operation a b result)
  | _, .binary op left right, type, _, _, .unwrapped _ unnamed undefined leftRun rightRun allowed,
      scope, env, start, agrees =>
    compute_binary_computes file p answers kind scope left right op type start env _ _ _ _ _
      (compute_value_lower deps kind nonGlobal leftRun scope env start agrees)
      (fun keep => compute_value_lower deps kind nonGlobal rightRun scope _ _ (agrees.keep keep))
      (fun a b => by
        have plain : isStored file type = false := by unfold isStored; rw [unnamed]
        simp only [opKind, plain, undefined, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [← deps.isLong type]
        exact .primitive a b allowed)
  | _, .convert target value, _, _, _, .convert (decl := decl) (representation := rep) found stored inner _,
      scope, env, start, agrees => by
    have primitive : file.storedPrimitive target.text = rep.text := by
      unfold File.storedPrimitive; rw [found]
      obtain ⟨name, body⟩ := decl
      simp only at stored
      subst body
      rfl
    obtain ⟨after, run, keeps, evaluation⟩ := compute_value_lower deps kind nonGlobal inner scope env start agrees
    rw [compute, primitive]
    exact ⟨after, run, keeps, .convert evaluation⟩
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
    obtain ⟨target, lookup, evaluation⟩ := deps.pureFunction (Nat.lt_succ_self _) found (params_length argRuns) body
    rw [compute, types]
    exact ⟨after, run, keeps, .apply lookup argsEval evaluation⟩
  | _, .listAppend target item name receiver, type, _, _, .listAppend first last, scope, env, start, agrees =>
    compute_append_computes file p answers kind scope target item name type receiver _ start env _ _ _ _ _
      (compute_value_lower deps kind nonGlobal first scope env start agrees)
      (fun keep => compute_value_lower deps kind nonGlobal last scope _ _ (agrees.keep keep))
      (fun a b => .listAppend a b) rfl
  | _, .method target name args receiver, type, _, _, .method (f := fn) found nonEmpty recvRun argRuns body,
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
    obtain ⟨lowered, lookup, result⟩ := deps.pureFunction (Nat.lt_succ_self _) found (method_length nonEmpty argRuns) body
    rw [compute]
    change _
    simp only [show methodKey receiver name.text = key from rfl, types]
    exact ⟨after, recvPrefix.then argPrefix, keeps_trans recvKeeps (keeps_at argKeeps
        (Nat.le_trans (Lower.run_le (compute file kind scope target receiver) start)
          (Lower.run_le (save target.position receiver recvCode.1) recvCode.2))),
      .apply lookup (.cons (recvStable after argKeeps) argsEval) result⟩
  | _, .matchValue subject _ arms position, type, _, _, .matchValue (arm := chosen) read selected body,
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
  | _, .forValue item collection collectionType accumulator initial ⟨steps, result⟩ position, type, _, _,
      .forValue itemValid accValid collectionRun iterates initialRun folded, scope, env, start, agrees => by
    let aCode := (compute file kind scope collection collectionType).run start
    let aSaved := (save collection.position collectionType aCode.1).run aCode.2
    obtain ⟨mid, leftPrefix, leftKeeps, leftStable⟩ :=
      compute_save aCode.1 p answers env _ _ collection.position collectionType
        start aCode.2 (Lower.run_le _ _)
        (compute_value_lower deps kind nonGlobal collectionRun scope env start agrees)
    let bCode := (compute file kind scope initial type).run aSaved.2
    let bSaved := (save initial.position type bCode.1).run bCode.2
    obtain ⟨after, rightPrefix, rightKeeps, rightStable⟩ :=
      compute_save bCode.1 p answers mid _ _ initial.position type
        aSaved.2 bCode.2 (Lower.run_le _ _)
        (compute_value_lower deps kind nonGlobal initialRun scope mid aSaved.2 (agrees.keep leftKeeps))
    have afterLeft : start ≤ aSaved.2 :=
      Nat.le_trans (Lower.run_le _ _) (Lower.run_le (save collection.position collectionType aCode.1) aCode.2)
    have retained := keeps_trans leftKeeps (keeps_at rightKeeps afterLeft)
    have afterRight : aSaved.2 ≤ bSaved.2 :=
      Nat.le_trans (Lower.run_le _ _) (Lower.run_le (save initial.position type bCode.1) bCode.2)
    let itemType := (file.iterationItem? collectionType).getD ""
    let bodyScope := (scope.bind item.text itemType).bind accumulator.text type
    let bodyCode := (computeBody file kind bodyScope result type (steps.getD [])).run bSaved.2
    have fresh : start ≤ bodyCode.2 :=
      Nat.le_trans (Nat.le_trans afterLeft afterRight) (Lower.run_le (computeBody file kind bodyScope result type (steps.getD [])) bSaved.2)
    have runtime := lowersIterations (target := after) (steps := bodyCode.1.steps)
        (stepValue := bodyCode.1.value) (fun {value state calls final} bodyRun => by
      have first := (agrees.keep retained).bind (name := item.text) (type := itemType)
        (value := value) (sourceName_protected itemValid)
      have both := first.bind (name := accumulator.text) (type := type)
        (value := state) (sourceName_protected accValid)
      exact compute_body_lower deps kind nonGlobal bodyRun bodyScope _ bSaved.2 both) folded
    have lastStep := RunPrefix.fold (name := temporary bodyCode.2) (type := type) (itemType := itemType)
      (at_ := atOf position) (leftStable after rightKeeps) iterates
      (rightStable after (keeps_refl bSaved.2 after)) runtime
    rw [compute]
    exact ⟨_, (leftPrefix.then rightPrefix).then lastStep,
      keeps_trans retained (keeps_fresh fresh _), .scoped (by simp) (by
        change ((temporary bodyCode.2, _) :: after).lookup (temporary bodyCode.2) = _
        simp)⟩
  | _, .ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ position, type, _, _,
      .ifValue leftRun rightRun branch, scope, env, start, agrees => by
    refine compute_if_computes file p answers kind scope left right op operandType type yesSteps noSteps
      yes no position start env _ _ _ _ _ _
      (compute_value_lower deps kind nonGlobal leftRun scope env start agrees)
      (fun keep => compute_value_lower deps kind nonGlobal rightRun scope _ _ (agrees.keep keep)) ?_ ?_
    · intro after n keep decision
      have body := by simpa only [decision, Bool.true_eq, ↓reduceIte] using branch
      exact compute_body_lower deps kind nonGlobal body scope after n (agrees.keep keep)
    · intro after n keep decision
      have body := by simpa only [decision, Bool.false_eq_true, ↓reduceIte] using branch
      exact compute_body_lower deps kind nonGlobal body scope after n (agrees.keep keep)
termination_by _ value _ _ _ _ _ _ _ _ => sizeOf value
decreasing_by
  all_goals
    simp_wf
    first | omega | have smaller := defaultBranchStepsSize steps; omega
                | have smaller := defaultBranchStepsSize yesSteps; omega
                | have smaller := defaultBranchStepsSize noSteps; omega

private theorem compute_body_lower (deps : Dependencies file p answers depth)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source : RuntimeEnv} {steps : List Buttermilk.Step} {ret type calls result},
      Source.RunBody file answers depth source steps ret type calls result →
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
private theorem lowerMatchFunction_runs (deps : Dependencies file p answers depth)
    (f : FnDecl) (source : RuntimeEnv) (calls : List Call) (result : Result)
    (agrees : ScopeAgreement { values := f.scope } source source)
    (run : Source.RunBody file answers depth source f.steps f.returnValue f.result.text calls result) :
    let lowered := lowerMatchFunction file f
    RunsBodyIR p answers lowered.returnValue source lowered.steps calls result := by
  unfold lowerMatchFunction
  exact compute_body_lower deps (fnKind (f.params.map (fun param : ParamDecl => param.name.text)))
    (fun name => by unfold fnKind; split <;> simp) run _ source 0 agrees

mutual
private def containsControl : Value → Bool
  | .matchValue .. | .matchCall .. | .ifValue .. | .forValue .. | .convert .. => true
  | .parts fields _ | .tag _ fields => fieldsContainControl fields
  | .binary _ left right | .range left right _ | .listAppend left right _ _ =>
    containsControl left || containsControl right
  | .list args _ | .call _ args => argsContainControl args
  | .method target _ args _ => containsControl target || argsContainControl args
  | _ => false

private def argsContainControl : List Value → Bool
  | [] => false
  | value :: rest => containsControl value || argsContainControl rest

private def fieldsContainControl : List (Name × Value) → Bool
  | [] => false
  | (_, value) :: rest => containsControl value || fieldsContainControl rest
end

private def stepsContainControl : List Buttermilk.Step → Bool
  | [] => false
  | .bind _ _ value :: steps => containsControl value || stepsContainControl steps
  | .call .. :: steps | .ask .. :: steps => stepsContainControl steps

mutual
private def predicateSteps : List Step → Bool
  | [] => false
  | .select _ _ _ (.comparison ..) _ :: _ => true
  | .fold _ _ _ _ _ _ _ _ body _ :: rest => predicateSteps body || predicateSteps rest
  | .select _ _ _ _ arms :: rest => predicateArms arms || predicateSteps rest
  | _ :: rest => predicateSteps rest

private def predicateArms : List (String × (List Step × Expr)) → Bool
  | [] => false
  | (_, steps, _) :: arms => predicateSteps steps || predicateArms arms
end

/-- Lower function control expressions through ordered IR steps. Straight-line
declarations still use the usual lowering. -/
def lowerSource (source : String) (file : File) : Program :=
  let plain := lower source file
  let functions := file.fns.map fun f =>
    if stepsContainControl f.steps || containsControl f.returnValue then lowerMatchFunction file f
    else lowerFn file f
  let types := if functions.any (fun f => predicateSteps f.steps) then plain.types ++ [conditionType]
    else plain.types
  { plain with functions, types }

private theorem plainScopedName (file : File) (kind : String → RefKind)
    (names : List (String × String)) (head : Name) (parts : List Name) :
    scopedName file kind { values := names } head parts = lowerName file kind names head parts := by
  cases parts <;> simp [scopedName]

private theorem plainPlatformArgument (file : File) (kind : String → RefKind)
    (names : List (String × String)) (argument : Value) :
    platformArgument file kind { values := names } argument = lowerPrint file kind names argument := by
  cases argument <;> simp [platformArgument, lowerPrint, plainScopedName]

private theorem replicate_length_map (args : List Value) (type : String) :
    List.replicate args.length type = args.map (fun _ => type) := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp [List.replicate_succ, ih]

mutual
private theorem legacy_value_lower (deps : Dependencies file p answers depth)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source value type calls result}, Source.RunValue file answers depth source value type calls result →
      containsControl value = false → calls = [] →
      ∀ names before, ScopeAgreement { values := names } source before →
      EvalIR p before (lowerValue file kind names value type) result
  | _, .number .., _, _, _, .number, _, _, _, _, _ => .number
  | _, .decimal .., _, _, _, .decimal, _, _, _, _, _ => .decimal
  | _, .text .., _, _, _, .text, _, _, _, _, _ => .text
  | _, .parts _ _, _, _, _, .parts fields, without, quiet, names, before, agrees =>
    .parts (legacy_fields_lower deps kind nonGlobal fields without quiet names before agrees)
  | _, .tag _ _, _, _, _, .tag fields, without, quiet, names, before, agrees =>
    .tag (legacy_fields_lower deps kind nonGlobal fields without quiet names before agrees)
  | _, .path head [], type, _, _, .tagAlone choice, _, _, _, _, _ => by
    simp only [lowerValue, List.isEmpty_nil, choice, Option.isSome_some, Bool.and_self, ↓reduceIte]
    exact .tag .nil
  | _, .path head parts, type, _, _, .path guard read projection, _, _, names, before, agrees => by
    have ordinary : (parts.isEmpty && (choiceOf? file type head.text).isSome) = false := by
      cases parts with
      | nil => simp [guard rfl]
      | cons => simp
    simp only [lowerValue, ordinary, Bool.false_eq_true, ↓reduceIte]
    rw [← plainScopedName file kind names head parts]
    exact scopedName_project file kind { values := names } head parts
      (readName_lower deps nonGlobal agrees read) projection
  | _, .range left right position, type, _, _, .range endpoint ordered first last,
      without, quiet, names, before, agrees => by
    obtain ⟨leftFree, rightFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨leftQuiet, rightQuiet⟩ := List.append_eq_nil_iff.mp quiet
    simp only [lowerValue, endpoint, Option.getD_some]
    exact .range ordered (legacy_value_lower deps kind nonGlobal first leftFree leftQuiet names before agrees)
      (legacy_value_lower deps kind nonGlobal last rightFree rightQuiet names before agrees)
  | _, .binary op left right, type, _, _, .primitive (decl := decl) found stored a b allowed,
      without, quiet, names, before, agrees => by
    obtain ⟨leftFree, rightFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨leftQuiet, rightQuiet⟩ := List.append_eq_nil_iff.mp quiet
    have primitive : isStored file type = true := by
      unfold isStored; rw [found]
      obtain ⟨name, body⟩ := decl
      simp only at stored
      subst body
      rfl
    simp only [lowerValue, opKind, primitive, ↓reduceIte]
    rw [← deps.isLong type]
    exact .primitive (legacy_value_lower deps kind nonGlobal a leftFree leftQuiet names before agrees)
      (legacy_value_lower deps kind nonGlobal b rightFree rightQuiet names before agrees) allowed
  | _, .binary op left right, type, _, _, .defined found a b inner, without, quiet, names, before, agrees => by
    obtain ⟨leftFree, rightFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨leftQuiet, rightQuiet⟩ := List.append_eq_nil_iff.mp quiet
    obtain ⟨notStored, expr, operation, value⟩ := deps.definedValue (Nat.lt_succ_self _) found inner
    simp only [lowerValue, opKind, notStored, found, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
    exact .defined operation (legacy_value_lower deps kind nonGlobal a leftFree leftQuiet names before agrees)
      (legacy_value_lower deps kind nonGlobal b rightFree rightQuiet names before agrees) value
  | _, .binary op left right, type, _, _, .unwrapped _ unnamed undefined a b allowed,
      without, quiet, names, before, agrees => by
    obtain ⟨leftFree, rightFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨leftQuiet, rightQuiet⟩ := List.append_eq_nil_iff.mp quiet
    have plain : isStored file type = false := by unfold isStored; rw [unnamed]
    simp only [lowerValue, opKind, plain, undefined, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [← deps.isLong type]
    exact .primitive (legacy_value_lower deps kind nonGlobal a leftFree leftQuiet names before agrees)
      (legacy_value_lower deps kind nonGlobal b rightFree rightQuiet names before agrees) allowed
  | _, .list items _, type, _, _, .list itemRun, without, quiet, names, before, agrees => by
    simp only [lowerValue]
    rw [← replicate_length_map]
    exact .list (legacy_args_lower deps kind nonGlobal itemRun without quiet names before agrees)
  | _, .call name args, _, _, _, .call (f := f) found argsRun body, without, quiet, names, before, agrees => by
    have types : file.paramTypes name.text = f.params.map (·.type.text) := by
      simp [File.paramTypes, found]
    obtain ⟨fn, lookup, ran⟩ := deps.pureFunction (Nat.lt_succ_self _) found (params_length argsRun) body
    simp only [lowerValue, types]
    exact .apply lookup (legacy_args_lower deps kind nonGlobal argsRun without quiet names before agrees) ran
  | _, .listAppend target item name receiver, type, _, _, .listAppend first last, without, quiet, names, before, agrees => by
    obtain ⟨firstFree, lastFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨firstQuiet, lastQuiet⟩ := List.append_eq_nil_iff.mp quiet
    simp only [lowerValue]
    exact .listAppend (legacy_value_lower deps kind nonGlobal first firstFree firstQuiet names before agrees)
      (legacy_value_lower deps kind nonGlobal last lastFree lastQuiet names before agrees)
  | _, .method target name args receiver, _, _, _, .method (f := f) found nonEmpty recv argsRun body,
      without, quiet, names, before, agrees => by
    obtain ⟨recvFree, argsFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨recvQuiet, argsQuiet⟩ := List.append_eq_nil_iff.mp quiet
    have types : (file.paramTypes (methodKey receiver name.text)).drop 1 = (f.params.drop 1).map (·.type.text) := by
      simp [File.paramTypes, found]
    obtain ⟨fn, lookup, ran⟩ := deps.pureFunction (Nat.lt_succ_self _) found (method_length nonEmpty argsRun) body
    simp only [lowerValue, types]
    exact .apply lookup (.cons
      (legacy_value_lower deps kind nonGlobal recv recvFree recvQuiet names before agrees)
      (legacy_args_lower deps kind nonGlobal argsRun argsFree argsQuiet names before agrees)) ran
  | _, .matchValue .., _, _, _, .matchValue .., without, _, _, _, _
  | _, .forValue .., _, _, _, .forValue .., without, _, _, _, _ => by simp [containsControl] at without
  | _, .ifValue .., _, _, _, .ifValue .., without, _, _, _, _ => by
    simp [containsControl] at without
termination_by structural _ _ _ _ _ run _ _ _ _ _ => run

private theorem legacy_args_lower (deps : Dependencies file p answers depth)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source args types calls results}, Source.RunArgs file answers depth source args types calls results →
      argsContainControl args = false → calls = [] →
      ∀ names before, ScopeAgreement { values := names } source before →
      EvalArgsIR p before (lowerArgs file kind names args types) results
  | _, [], [], _, _, .nil, _, _, _, _, _ => .nil
  | _, _ :: _, _ :: _, _, _, .cons first rest, without, quiet, names, before, agrees => by
    obtain ⟨firstFree, restFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨firstQuiet, restQuiet⟩ := List.append_eq_nil_iff.mp quiet
    exact .cons (legacy_value_lower deps kind nonGlobal first firstFree firstQuiet names before agrees)
      (legacy_args_lower deps kind nonGlobal rest restFree restQuiet names before agrees)
termination_by structural _ _ _ _ _ run _ _ _ _ _ => run

private theorem legacy_fields_lower (deps : Dependencies file p answers depth)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source fields types calls results}, Source.RunFields file answers depth source fields types calls results →
      fieldsContainControl fields = false → calls = [] →
      ∀ names before, ScopeAgreement { values := names } source before →
      EvalFieldsIR p before (lowerFields file kind names fields types) results
  | _, [], _, _, _, .nil, _, _, _, _, _ => .nil
  | _, _ :: _, _ :: _, _, _, .cons first rest, without, quiet, names, before, agrees => by
    obtain ⟨firstFree, restFree⟩ := Bool.or_eq_false_iff.mp without
    obtain ⟨firstQuiet, restQuiet⟩ := List.append_eq_nil_iff.mp quiet
    exact .cons (legacy_value_lower deps kind nonGlobal first firstFree firstQuiet names before agrees)
      (legacy_fields_lower deps kind nonGlobal rest restFree restQuiet names before agrees)
termination_by structural _ _ _ _ _ run _ _ _ _ _ => run
end

mutual
private theorem legacy_value_silent :
    ∀ {value type calls result}, Source.RunValue file answers depth env value type calls result →
      containsControl value = false → calls = []
  | _, _, _, _, .decimal, _ | _, _, _, _, .number, _ | _, _, _, _, .text, _ |
    _, _, _, _, .tagAlone _, _ | _, _, _, _, .path .., _ => rfl
  | _, _, _, _, .parts fields, free | _, _, _, _, .tag fields, free =>
    legacy_fields_silent fields free
  | .binary .., _, _, _, .primitive _ _ first rest _, free |
    .binary .., _, _, _, .defined _ first rest _, free |
    .binary .., _, _, _, .unwrapped _ _ _ first rest _, free |
    .range .., _, _, _, .range _ _ first rest, free |
    .listAppend .., _, _, _, .listAppend first rest, free => by
    obtain ⟨a, b⟩ := Bool.or_eq_false_iff.mp free
    simp [legacy_value_silent first a, legacy_value_silent rest b]
  | _, _, _, _, .list args, free | _, _, _, _, .call _ args _, free =>
    legacy_args_silent args free
  | .method .., _, _, _, .method _ _ recv args _, free => by
    obtain ⟨a, b⟩ := Bool.or_eq_false_iff.mp free
    simp [legacy_value_silent recv a, legacy_args_silent args b]
  | .matchValue .., _, _, _, .matchValue .., free
  | .forValue .., _, _, _, .forValue .., free => by simp [containsControl] at free
  | .ifValue .., _, _, _, .ifValue .., free => by simp [containsControl] at free
  | .convert .., _, _, _, .convert .., free => by simp [containsControl] at free
termination_by structural _ _ _ _ run _ => run

private theorem legacy_args_silent :
    ∀ {values types calls results}, Source.RunArgs file answers depth env values types calls results →
      argsContainControl values = false → calls = []
  | _, _, _, _, .nil, _ => rfl
  | _ :: _, _, _, _, .cons first rest, free => by
    obtain ⟨a, b⟩ := Bool.or_eq_false_iff.mp free
    simp [legacy_value_silent first a, legacy_args_silent rest b]
termination_by structural _ _ _ _ run _ => run

private theorem legacy_fields_silent :
    ∀ {fields types calls results}, Source.RunFields file answers depth env fields types calls results →
      fieldsContainControl fields = false → calls = []
  | _, _, _, _, .nil, _ => rfl
  | _ :: _, _, _, _, .cons first rest, free => by
    obtain ⟨a, b⟩ := Bool.or_eq_false_iff.mp free
    simp [legacy_value_silent first a, legacy_fields_silent rest b]
termination_by structural _ _ _ _ run _ => run
end

private theorem legacy_platform_args (deps : Dependencies file p answers depth)
    (nonGlobal : ∀ name, kind name ≠ .value) (agrees : ScopeAgreement { values := names } source env)
    (read : Source.ReadArgs file answers depth source arguments values) :
    EvalAllIR p env (arguments.map (lowerPrint file kind names)) values := by
  have same : arguments.map (platformArgument file kind { values := names }) =
      arguments.map (lowerPrint file kind names) :=
    List.map_congr_left fun arg _ => plainPlatformArgument file kind names arg
  rw [← same]
  exact lower_platform_args deps nonGlobal agrees read

private theorem legacy_body_lower (deps : Dependencies file p answers depth)
    (kind : String → RefKind) (nonGlobal : ∀ name, kind name ≠ .value) :
    ∀ {source steps ret type calls result}, Source.RunBody file answers depth source steps ret type calls result →
      stepsContainControl steps = false → containsControl ret = false →
      ∀ names before, ScopeAgreement { values := names } source before →
      RunsBodyIR p answers (lowerReturn file kind names steps ret type) before
        (lowerSteps file kind names steps) calls result
  | _, [], _, _, _, _, .ret value, _, retFree, names, before, agrees => by
    simp only [lowerReturn, finalNames, lowerSteps]
    have quiet := legacy_value_silent value retFree
    rw [quiet]
    exact .nil (legacy_value_lower deps kind nonGlobal value retFree quiet names before agrees)
  | _, .bind name t v :: steps, ret, type, _, _, .bind (bound := bound) nameOk value rest,
      without, retFree, names, before, agrees => by
    obtain ⟨valueFree, restFree⟩ := Bool.or_eq_false_iff.mp without
    have quiet := legacy_value_silent value valueFree
    simp only [lowerSteps, lowerReturn, finalNames, quiet, List.nil_append]
    exact .bind (legacy_value_lower deps kind nonGlobal value valueFree quiet names before agrees)
      (legacy_body_lower deps kind nonGlobal rest restFree retFree _
        ((name.text, bound) :: before) (agrees.bind (sourceName_protected nameOk)))
  | _, .call _ _ arguments :: steps, _, _, _, _, .call inputs rest, without, retFree, names, before, agrees => by
    simp only [lowerSteps, lowerReturn, finalNames]
    exact .call (legacy_platform_args deps nonGlobal agrees inputs) (legacy_body_lower deps kind nonGlobal rest without retFree names before agrees)
  | _, .ask name t _ _ arguments :: steps, _, _, _, _, .ask nameOk inputs reply rest,
      without, retFree, names, before, agrees => by
    have safe : Protected 0 name.text := by
      rcases nameOk with discarded | legal
      · rw [discarded]; exact discardedName_protected
      · exact sourceName_protected legal
    simp only [lowerSteps, lowerReturn, finalNames]
    exact .ask (legacy_platform_args deps nonGlobal agrees inputs) reply (legacy_body_lower deps kind nonGlobal rest without retFree _ _ (agrees.bind safe))
termination_by structural _ _ _ _ _ _ run _ _ _ _ _ => run

mutual
private theorem fitsContainsNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {v : Value} {type : String}, Fits file test env v type → containsControl v = false
  | _, _, .decimal .. | _, _, .number .. | _, _, .text .. | _, _, .path .. | _, _, .tagAlone .. => rfl
  | _, _, .parts _ _ _ h | _, _, .tag _ _ _ _ h => fieldsFitContainNoMatch h
  | _, _, .binary _ _ left right _ | _, _, .range _ _ left right _ | _, _, .listAppend _ _ left right _ =>
    by simp [containsControl, fitsContainsNoMatch left, fitsContainsNoMatch right]
  | _, _, .list _ _ _ _ h _ => itemsFitContainNoMatch h
  | _, _, .call _ _ _ h => argsFitContainNoMatch h
  | _, _, .method _ _ _ _ _ _ _ recv args =>
    by simp [containsControl, fitsContainsNoMatch recv, argsFitContainNoMatch args]
termination_by structural _ _ h => h

private theorem itemsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {values : List Value} {type : String}, FitsItems file test env values type → argsContainControl values = false
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [argsContainControl, fitsContainsNoMatch h, itemsFitContainNoMatch rest]
termination_by structural _ _ h => h

private theorem argsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {values : List Value} {params : List ParamDecl}, FitsArgs file test env values params → argsContainControl values = false
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [argsContainControl, fitsContainsNoMatch h, argsFitContainNoMatch rest]
termination_by structural _ _ h => h

private theorem fieldsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {fields : List (Name × Value)} {parts : List PartDecl},
    FitsParts file test env fields parts → fieldsContainControl fields = false
  | _, _, .nil => rfl
  | _, _, .cons _ h rest => by simp [fieldsContainControl, fitsContainsNoMatch h, fieldsFitContainNoMatch rest]
termination_by structural _ _ h => h
end

private theorem validStepsContainNoMatch (file : File) (needs : List String) (result : String)
    (returnValue : Value) : ∀ env steps, ValidSteps file needs result returnValue env steps →
      (stepsContainControl steps || containsControl returnValue) = false
  | _, [], h => fitsContainsNoMatch h
  | env, .bind name type value :: steps, h => by
    have rest := validStepsContainNoMatch file needs result returnValue ((name.text, type.text) :: env) steps h.2.2.2.2.2
    simpa [stepsContainControl, fitsContainsNoMatch h.2.2.2.2.1] using rest
  | env, .call _ _ _ :: steps, h => validStepsContainNoMatch file needs result returnValue env steps h.2.2.2.2
  | env, .ask name type _ _ _ :: steps, h =>
    validStepsContainNoMatch file needs result returnValue (askScope env name.text type.text) steps h.2.2.2.2.2.2.2

private theorem ordinaryStepsNoPredicate (file : File) (kind : String → RefKind) :
    ∀ names steps, predicateSteps (lowerSteps file kind names steps) = false
  | _, [] => by simp [lowerSteps, predicateSteps]
  | names, .bind name t _ :: steps => by
    simpa [lowerSteps, predicateSteps] using ordinaryStepsNoPredicate file kind ((name.text, t.text) :: names) steps
  | names, .call .. :: steps => by
    simpa [lowerSteps, predicateSteps] using ordinaryStepsNoPredicate file kind names steps
  | names, .ask name t _ _ _ :: steps => by
    simpa [lowerSteps, predicateSteps] using ordinaryStepsNoPredicate file kind ((name.text, t.text) :: names) steps

/-- Files in the original match-free validity fragment retain their exact IR. -/
theorem lowerSource_eq_lower (source : String) (file : File) (valid : Valid file) :
    lowerSource source file = lower source file := by
  have sameFunctions : file.fns.map (fun f =>
      if stepsContainControl f.steps || containsControl f.returnValue then lowerMatchFunction file f
      else lowerFn file f) = (lower source file).functions := by
    simp only [lower]
    apply List.map_congr_left
    intro f member
    have fn := valid.2.2.2.2.2.2.2.2.1 f member
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, steps⟩ := fn
    simp [validStepsContainNoMatch file (f.needs.map (·.text)) f.result.text f.returnValue f.scope f.steps steps]
  have noPredicates : (lower source file).functions.any (fun f => predicateSteps f.steps) = false := by
    simp [lower, lowerFn, ordinaryStepsNoPredicate]
  unfold lowerSource
  simp only [sameFunctions, noPredicates, Bool.false_eq_true, ↓reduceIte]

/-- The declaration conditions used by preservation. Function bodies may use
matches. Constants and defined operations use the original expression IR. -/
structure LoweringInputs (file : File) : Prop where
  uniqueValues : (file.values.map (·.name.text)).Nodup
  valuesFit : ∀ decl ∈ file.values, ValidValueDecl file decl
  operationsFit : ∀ decl ∈ file.ops, ValidOpDecl file decl
  parameterNames : ∀ f ∈ file.fns, ∀ param ∈ f.params, ValidLowerName param.name.text

private theorem definedInputs (inputs : LoweringInputs file)
    (resolved : file.definedOp? type op = some (l, r, body)) :
    isStored file type = false ∧ ValidParamName l.text ∧ ValidParamName r.text ∧ containsControl body = false := by
  obtain ⟨d, member, found⟩ := List.exists_of_findSome?_eq_some resolved
  cases form : d.form with
  | short => simp [form] at found
  | defined opName left right result =>
    simp only [form] at found
    split at found
    · rename_i matched
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      obtain ⟨declared, permits, compatible, bodyValid⟩ := inputs.operationsFit d member
      have typeFound := permits
      rw [matched.1] at typeFound
      rw [form] at compatible bodyValid
      cases found
      refine ⟨?_, bodyValid.1.1, bodyValid.1.2.1, fitsContainsNoMatch bodyValid.2.2⟩
      unfold isStored
      rw [typeFound]
      obtain ⟨name, layout⟩ := declared
      cases layout <;> simp_all [FormFits]
    · simp at found

private theorem agrees_empty : ScopeAgreement { values := [] } [] [] := by
  exact ⟨fun _ => rfl, fun _ h => by cases h⟩

private theorem param_protected (legal : ValidParamName name) : Protected start name := by
  rcases legal with unused | ordinary
  · rw [unused]
    exact discardedName_protected
  · exact sourceName_protected ordinary

private theorem agrees_params (safe : ∀ param ∈ params, Protected 0 param.name.text)
    (arity : params.length = args.length) :
    ScopeAgreement { values := params.map (fun param : ParamDecl => (param.name.text, param.type.text)) }
      (bindParams params args) (bindParams params args) := by
  induction params generalizing args with
  | nil =>
    cases args
    · exact agrees_empty
    · simp at arity
  | cons param rest ih =>
    cases args with
    | nil => simp at arity
    | cons value tail =>
      have h := ih (fun p mem => safe p (List.mem_cons_of_mem _ mem)) (by simpa using arity)
      exact h.bind (safe param List.mem_cons_self)

/-- The public IR resolves calls to the chosen lowering of that source function. -/
private theorem lowerSource_find {file : File} (found : file.fnNamed? key = some f) :
    (lowerSource source file).functions.find? (·.name == key) =
      some (if stepsContainControl f.steps || containsControl f.returnValue then lowerMatchFunction file f
            else lowerFn file f) := by
  unfold lowerSource
  rw [List.find?_map]
  have same :
      ((fun g : Function => g.name == key) ∘ fun f => if stepsContainControl f.steps || containsControl f.returnValue
        then lowerMatchFunction file f else lowerFn file f) =
      (fun f : FnDecl => f.name.text == key) := by
    funext f
    simp only [Function.comp_apply]
    split <;> simp [lowerMatchFunction, lowerFn]
  rw [same]
  unfold File.fnNamed? at found
  rw [found]
  rfl

private theorem function_runs_lower (deps : Dependencies file (lowerSource source file) answers depth)
    (inputs : LoweringInputs file) (found : file.fnNamed? key = some f) (arity : f.params.length = args.length)
    (execution : Source.RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    ∃ fn, (lowerSource source file).functions.find? (·.name == key) = some fn ∧
      RunsBodyIR (lowerSource source file) answers fn.returnValue (bindNames fn.params args) fn.steps calls r := by
  have member := List.mem_of_find?_eq_some found
  have agrees : ScopeAgreement { values := f.scope } (bindParams f.params args) (bindParams f.params args) :=
    agrees_params (fun param mem => sourceName_protected (inputs.parameterNames f member param mem)) arity
  have lookup := lowerSource_find (source := source) found
  split at lookup
  · refine ⟨lowerMatchFunction file f, lookup, ?_⟩
    simpa only [lowerMatchFunction, lowerFn, FnDecl.scope, bindNames_scope] using
      lowerMatchFunction_runs deps f _ calls r agrees execution
  · rename_i free
    have notMatch : (stepsContainControl f.steps || containsControl f.returnValue) = false := by simpa using free
    obtain ⟨stepsFree, retFree⟩ := Bool.or_eq_false_iff.mp notMatch
    refine ⟨lowerFn file f, lookup, ?_⟩
    simp only [lowerFn, FnDecl.scope, bindNames_scope]
    exact legacy_body_lower deps _ (fun name => by unfold fnKind; split <;> simp)
      execution stepsFree retFree _ _ agrees

/-- Finite source execution invokes a global value, operator, or function at a
smaller depth. This closes the dependency assumptions used by the body proof. -/
private theorem program_dependencies (file : File) (source : String) (answers : List Answer)
    (inputs : LoweringInputs file) (depth : Nat) :
    Dependencies file (lowerSource source file) answers depth := by
  induction depth using Nat.strongRecOn with
  | ind current ih =>
    constructor
    · intro type
      have original := lower_isLong source file type
      unfold lowerSource Program.isLong
      dsimp only
      split <;> simp_all [Program.isLong, conditionType, List.any_append]
    · intro decl key type env result below smaller found sourceValue
      have valid := inputs.valuesFit decl (List.mem_of_find?_eq_some found)
      have lookup := lower_values_find (source := source) file inputs.uniqueValues key
      rw [found, Option.map_some] at lookup
      exact .value lookup
        (legacy_value_lower (ih below smaller) allLocal (fun _ => by simp [allLocal])
          sourceValue (fitsContainsNoMatch valid.2.2.2) rfl [] [] agrees_empty)
    · intro type op l r body a b result below smaller found sourceValue
      obtain ⟨different, left, right, free⟩ := definedInputs inputs found
      have operation := lower_definedOp (source := source) file type op
      rw [found, Option.map_some] at operation
      have agrees : ScopeAgreement { values := [(l.text, type), (r.text, type)] }
          [(l.text, a), (r.text, b)] [(l.text, a), (r.text, b)] :=
        (agrees_empty.bind (param_protected right)).bind (param_protected left)
      exact ⟨different, _, operation,
        legacy_value_lower (ih below smaller) allParam (fun _ => by simp [allParam])
          sourceValue free rfl _ _ agrees⟩
    · intro key f args result below smaller found arity execution
      obtain ⟨fn, seen, ran⟩ := function_runs_lower (ih below smaller) inputs found arity execution
      exact ⟨fn, seen, ran.toPure rfl⟩

/-- A complete source function execution and the emitted function agree on its
result and its ordered platform calls. -/
theorem lowerSource_function_preserves (inputs : LoweringInputs file)
    (found : file.fnNamed? key = some f) (arity : f.params.length = args.length)
    (execution : Source.RunBody file answers depth (bindParams f.params args) f.steps f.returnValue
      f.result.text calls r) :
    ∃ fn, (lowerSource source file).functions.find? (·.name == key) = some fn ∧
      RunsBodyIR (lowerSource source file) answers fn.returnValue (bindNames fn.params args) fn.steps calls r :=
  function_runs_lower (program_dependencies file source answers inputs depth) inputs found arity execution

private theorem source_answer_args_lower (deps : Dependencies file p (answers : List Answer) depth) (env : RuntimeEnv) :
    ∀ {values params results}, Source.RunAnswerArgs file answers depth env values params results →
      ∀ names before, ScopeAgreement { values := names } env before →
      (∀ pair ∈ params.zip values, AnswerArgFits file names pair.1.type.text pair.2) →
      EvalAllIR p before (lowerAnswerArgs file names values params) results
  | [], [], _, .nil, _, _, _, _ => .nil
  | .path head parts :: values, param :: params, _, .any any read project rest, names, before, agrees, fit => by
    have tailFit : ∀ pair ∈ params.zip values, AnswerArgFits file names pair.1.type.text pair.2 :=
      fun pair mem => fit pair (List.mem_cons_of_mem _ mem)
    simp only [lowerAnswerArgs, any, beq_self_eq_true, ↓reduceIte]
    have path := scopedName_project file allLocal { values := names } head parts
      (readName_lower deps (fun _ => by simp [allLocal]) agrees read) project
    exact .cons (by simpa only [plainScopedName, lowerPrint] using path)
      (source_answer_args_lower deps env rest names before agrees tailFit)
  | value :: values, param :: params, _, .typed typed evaluated rest, names, before, agrees, fit => by
    have tailFit : ∀ pair ∈ params.zip values, AnswerArgFits file names pair.1.type.text pair.2 :=
      fun pair mem => fit pair (List.mem_cons_of_mem _ mem)
    have complete := fit (param, value) List.mem_cons_self
    have valueFits : Fits file true names value param.type.text := by
      rcases complete with any | correct
      · exact absurd any.1 typed
      · exact correct.2
    have different : (param.type.text == "any") = false := by simpa using typed
    simp only [lowerAnswerArgs, different, Bool.false_eq_true, ↓reduceIte]
    exact .cons (legacy_value_lower deps allLocal (fun _ => by simp [allLocal])
      evaluated (fitsContainsNoMatch valueFits) rfl names before agrees)
      (source_answer_args_lower deps env rest names before agrees tailFit)
termination_by structural _ _ _ run _ _ _ _ => run

private theorem source_test_lines_lower (inputs : LoweringInputs file) :
    ∀ {answers env lines record}, Source.RunTestLines file depth answers env lines record →
      ∀ names ran before, ValidTestLines file names ran lines → ScopeAgreement { values := names } env before →
      RunsTestIR (lowerSource source file) answers before (lowerTestSteps file names lines)
        (lowerTestCall file names lines) record
  | answers, env, .bind name t value :: lines, _, .bind legal evaluated rest, names, ran, before, valid, agrees => by
    have deps := program_dependencies file source answers inputs depth
    have free := fitsContainsNoMatch valid.2.2.2.2.1
    have init := legacy_value_lower deps allLocal (fun _ => by simp [allLocal]) evaluated free rfl names before agrees
    simp only [lowerTestSteps, lowerTestCall]
    exact .bind init (source_test_lines_lower inputs rest _ ran _ valid.2.2.2.2.2
      (agrees.bind (sourceName_protected legal)))
  | answers, env, .answer contract operation args value :: lines, _, .answer (c := c) (o := op)
      contractFound opFound argsRead answer rest, names, ran, before, valid, agrees => by
    have deps := program_dependencies file source answers inputs depth
    obtain ⟨c', op', contractFound', opFound', _, _, fits, valueFits⟩ := valid.2.1
    rw [contractFound] at contractFound'
    cases contractFound'
    rw [opFound] at opFound'
    cases opFound'
    have operationFound : answerOp? file contract.text operation.text = some op := by
      simp [answerOp?, contractFound, opFound]
    simp only [lowerTestSteps, lowerTestCall, operationFound, Option.map_some, Option.getD_some]
    exact .answer (source_answer_args_lower deps env argsRead names before agrees fits)
      (legacy_value_lower deps allLocal (fun _ => by simp [allLocal])
        answer (fitsContainsNoMatch valueFits) rfl names before agrees)
      (source_test_lines_lower inputs rest names ran before valid.2.2 agrees)
  | answers, env, .run entry args :: _, _, .run (f := f) found argRuns body, names, ran, before, valid, agrees => by
    have deps := program_dependencies file source answers inputs depth
    obtain ⟨f', evaluated, _, fit⟩ := valid.2.1
    rw [found] at evaluated
    cases evaluated
    have types : file.paramTypes entry.text = f.params.map (·.type.text) := by simp [File.paramTypes, found]
    obtain ⟨fn, lookup, execution⟩ := function_runs_lower deps inputs found (params_length argRuns) body
    simp only [lowerTestSteps, lowerTestCall, types]
    exact .run lookup
      (legacy_args_lower deps allLocal (fun _ => by simp [allLocal])
        argRuns (argsFitContainNoMatch fit) rfl names before agrees) execution
termination_by structural _ _ _ _ run _ _ _ _ _ => run

-- #region lower-source-preserves
/-- Every successful finite source test has exactly the same record in the
emitted IR, including all platform calls in their source order. -/
theorem lowerSource_preserves_test (inputs : LoweringInputs file) (valid : ValidTest file t)
    (execution : Source.RunsTest file t record) (other : TestRecord) :
    RunsTestIR (lowerSource source file) [] [] (lowerTest file t).steps (lowerTest file t).call other
      ↔ other = record := by
  obtain ⟨depth, run⟩ := execution
  have same := source_test_lines_lower (source := source) inputs run [] false [] valid.2 agrees_empty
  constructor
  · intro emits
    exact runsTestIR_det emits same
  · rintro rfl
    exact same
-- #endregion lower-source-preserves

private theorem walk_mem_own (key : α → Name) (own : α → List Error) (id : ErrorId) (what : String) :
    ∀ {items : List α} (seen : List (String × Position)) {item error}, item ∈ items → error ∈ own item →
      error ∈ walk key own id what seen items
  | [], _, _, _, member, _ => by cases member
  | first :: rest, seen, item, error, member, ownError => by
    rcases List.mem_cons.mp member with same | later
    · subst item
      simp [walk, ownError]
    · have h := walk_mem_own key own id what (addSeen seen (key first)) later ownError
      simp [walk, h]

private theorem checked_parameter_names (passed : fnErrorsInMode file f true = []) :
    ∀ param ∈ f.params, ValidLowerName param.name.text := by
  intro param member
  apply (lowerNameError?_eq_none_iff .V1 "a parameter name" param.name.text param.name.position).mp
  cases named : lowerNameError? .V1 "a parameter name" param.name.text param.name.position with
  | none => rfl
  | some error =>
    have errorId : error.id = .V1 := by
      unfold lowerNameError? at named
      split at named
      · cases named; rfl
      · split at named
        · cases named; rfl
        · split at named <;> cases named <;> rfl
    have ownError : error ∈ fnParamErrors file param := by simp [fnParamErrors, named]
    have walked := walk_mem_own (·.name) (fnParamErrors file) .F2 "parameter" [] member ownError
    have reported : error ∈ fnErrors file f := by
      unfold fnErrors
      simp only [List.mem_append, walked, true_or, or_true]
    have survives : (error.id != .MA0 && error.id != .IF0 && error.id != .R0 && error.id != .FO0 && error.id != .O10 && error.id != .W5 && error.id != .L9) = true := by simp [errorId]
    have kept : error ∈ (fnErrors file f).filter (fun e => e.id != .MA0 && e.id != .IF0 && e.id != .R0 && e.id != .FO0 && e.id != .O10 && e.id != .W5 && e.id != .L9) :=
      List.mem_filter.mpr ⟨reported, survives⟩
    simp only [fnErrorsInMode, ↓reduceIte] at passed
    rw [passed] at kept
    exact False.elim (List.not_mem_nil kept)

private theorem checked_inputs (ok : check file = []) :
    LoweringInputs file ∧ ∀ t ∈ file.tests, ValidTest file t := by
  unfold check at ok
  simp only [List.map_eq_nil_iff, List.append_eq_nil_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨decls, _⟩, _⟩, _⟩, tests⟩, _⟩, _⟩ := ok
  have parts := (checkDeclsInMode_eq_nil_iff file (writable file) true [] [] [] [] file.decls).mp decls
  have values := (walk_eq_nil_iff (·.name) (valueErrors file) .V2 "declaration" [] file.values).mp parts.2.1
  unfold testsErrors at tests
  have checkedTests := (walk_eq_nil_iff (·.name) (testErrors file) .X1 "test" [] file.tests).mp tests
  refine ⟨⟨values.2.1, ?_, ?_, ?_⟩, ?_⟩
  · exact fun decl mem => (valueErrors_eq_nil_iff file decl).mp (values.1 decl mem)
  · exact fun decl mem => (opErrors_eq_nil_iff file decl).mp (parts.2.2.1 decl mem)
  · exact fun f mem => checked_parameter_names (parts.2.2.2.1 f mem)
  · exact fun t mem => (testErrors_eq_nil_iff file t).mp (checkedTests.1 t mem)

/-- Every successful source function execution in a checked program has the
same result and call trace in the emitted function. -/
theorem checked_lowerSource_function_preserves (ok : check file = [])
    (found : file.fnNamed? key = some f) (arity : f.params.length = args.length)
    (execution : Source.RunBody file answers depth (bindParams f.params args) f.steps f.returnValue
      f.result.text calls r) :
    ∃ fn, (lowerSource source file).functions.find? (·.name == key) = some fn ∧
      RunsBodyIR (lowerSource source file) answers fn.returnValue (bindNames fn.params args) fn.steps calls r :=
  lowerSource_function_preserves (checked_inputs ok).1 found arity execution

-- #region checked-lower-source-preserves
/-- A successful source test in a checked program has exactly the same result
and ordered trace of platform calls after lowering the whole program. -/
theorem checked_lowerSource_preserves_test (ok : check file = []) (member : t ∈ file.tests)
    (execution : Source.RunsTest file t record) (other : TestRecord) :
    RunsTestIR (lowerSource source file) [] [] (lowerTest file t).steps (lowerTest file t).call other
      ↔ other = record := by
  have inputs := checked_inputs ok
  exact lowerSource_preserves_test inputs.1 (inputs.2 t member) execution other
-- #endregion checked-lower-source-preserves

end Buttermilk.IR
