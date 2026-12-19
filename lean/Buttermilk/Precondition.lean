import Buttermilk.CallEstimate
import Buttermilk.ParameterContracts
import Buttermilk.FieldAddition

/-! Check each call in its own lexical scope. A function's own requirement bounds its parameter. Other parameters and platform
answers still hide globals of the same name. -/

namespace Buttermilk.Verification

/-- Known fields of the visible local record bindings. -/
abbrev RecordScope := String → Name → Estimate

def updateRecord (records : RecordScope) (name : String) (fields : Name → Estimate) : RecordScope :=
  fun root field => if root = name then fields field else records root field

def emptyRecords : RecordScope := fun _ _ => .unknown

/-- Each known field belongs to the visible binding of its record. -/
def RecordModels (records : RecordScope) (env : Env) : Prop :=
  ∀ root field b, records root field = .known b →
    ∃ r x, env.lookup root = some r ∧ r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi

theorem emptyRecords_sound (env : Env) : RecordModels emptyRecords env := by
  intro root field b h
  contradiction

theorem RecordModels.bind {records : RecordScope} {env : Env} {name : String}
    {fields : Name → Estimate} {r : Result} (hs : RecordModels records env)
    (bound : ∀ field b, fields field = .known b →
      ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi) :
    RecordModels (updateRecord records name fields) ((name, r) :: env) := by
  intro root field b known
  by_cases same : root = name
  · subst root
    obtain ⟨x, projected, lo, hi⟩ := bound field b (by simpa [updateRecord] using known)
    exact ⟨r, x, by simp, projected, lo, hi⟩
  · obtain ⟨old, x, found, projected, lo, hi⟩ := hs root field b
      (by simpa [updateRecord, same] using known)
    have different : (root == name) = false := by simpa using same
    exact ⟨old, x, by simpa only [List.lookup_cons, different] using found, projected, lo, hi⟩

private def literalFieldEstimate (file : File) (s : Scope) (ty : String) (field : Name) :
    Value → Estimate
  | .parts fields _ =>
    match fieldInitializer field.text fields (file.partTypes ty) with
    | some (fieldType, value) => estimateCall file s fieldType value
    | none => .unknown
  | _ => .unknown

private theorem literalFieldEstimate_sound {file : File} {s : Scope} {env : Env} {ty : String}
    {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : literalFieldEstimate file s ty field v = .known b) (hs : Models s env)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v <;> try simp [literalFieldEstimate] at known
  case parts fields pos =>
    split at known <;> try contradiction
    rename_i fty fv selected
    cases ev with
    | parts eval =>
      obtain ⟨value, lookup, computed⟩ := fieldInitializer_sound selected eval
      obtain ⟨x, rfl, lo, hi⟩ := estimateCall_sound hs _ known computed
      exact ⟨x, by simp [Result.project, lookup], lo, hi⟩

def bindRecord (file : File) (scope : Scope) (records : RecordScope) (n t : Name) (v : Value) :
    RecordScope :=
  updateRecord records n.text fun field =>
    match literalFieldEstimate file scope t.text field v with
    | .known b => .known b
    | _ => .unknown

/-- A local record bound describes the initializer evaluated in the original scope. -/
theorem bindRecord_sound {withMatch : Bool} {file : File} {scope : Scope} {records : RecordScope}
    {env : Env} {n t : Name} {v : Value} {r : Result} (hs : Models scope env)
    (hr : RecordModels records env) (he : SourceEvaluates file withMatch env v t.text r) :
    RecordModels (bindRecord file scope records n t v) ((n.text, r) :: env) := by
  apply hr.bind
  intro field b known
  split at known <;> try contradiction
  rename_i bounds estimated
  cases known
  exact literalFieldEstimate_sound estimated hs he

structure Obligation where
  fn : String
  pre : Predicate
  scope : Scope
  arg : Value
  type : String
  receiver : Option (Value × String × Name) := none
  records : RecordScope := emptyRecords

/-- Keep the bounds of a binding when its value can be estimated safely. -/
def bindLocal (file : File) (s : Scope) (n t : Name) (v : Value) : Scope :=
  (n.text, match estimateCall file s t.text v with
    | .known b => some b
    | _ => none) :: s

/-- Evaluation of a binding preserves the correspondence of the two scopes. -/
theorem bindLocal_sound {withMatch : Bool} {file : File} {s : Scope} {env : Env} {n t : Name}
    {v : Value} {r : Result} (hs : Models s env) (he : SourceEvaluates file withMatch env v t.text r) :
    Models (bindLocal file s n t v) ((n.text, r) :: env) :=
  hs.bind n.text (by
    intro b hb
    split at hb <;> try contradiction
    cases hb
    exact estimateCall_sound hs v (by assumption) he)

/-- The type checker has already checked the arity and the clause subject. -/
def obligation (file : File) (s : Scope) (records : RecordScope) (key : String) (args : List Value) : List Obligation :=
  match file.fnNamed? key, args with
  | some { pre := clauses, params := ps, .. }, vs =>
    clauses.filterMap fun c =>
      match c.sumField, ps.zip vs with
      | some field, [(receiver, record), (p, v)] =>
        some ⟨key, c, s, v, p.type.text, some (record, receiver.type.text, field), records⟩
      | _, pairs =>
        (pairs.find? (·.1.name.text == c.subject.text)).map fun (p, v) => ⟨key, c, s, v, p.type.text, none, records⟩
  | _, _ => []

mutual
/-- Nested calls have obligations even when their enclosing call has none. -/
def calls (file : File) (s : Scope) (records : RecordScope) : Value → List Obligation
  | .call fn args => obligation file s records fn.text args ++ argCalls file s records args
  | .method v fn args receiver =>
    obligation file s records (methodKey receiver fn.text) (v :: args) ++ calls file s records v ++ argCalls file s records args
  | .range a b _ => calls file s records a ++ calls file s records b
  | .binary _ a b => calls file s records a ++ calls file s records b
  | .tag _ fields | .parts fields _ => fieldCalls file s records fields
  | .list vs _ => argCalls file s records vs
  | .matchValue _ arms _ => armCalls file s records arms
  | .forValue item collection _ accumulator initial body _ =>
    calls file s records collection ++ calls file s records initial ++
      branchCalls file ((accumulator.text, none) :: (item.text, none) :: s)
        (updateRecord (updateRecord records item.text (fun _ => .unknown)) accumulator.text (fun _ => .unknown)) body
  | .ifValue op left right operandType yes no _ =>
    calls file s records left ++ calls file s records right ++
      branchCalls file (refineBranch file s operandType op.op true left right) records yes ++
      branchCalls file (refineBranch file s operandType op.op false left right) records no
  | _ => []
termination_by value => sizeOf value

def argCalls (file : File) (s : Scope) (records : RecordScope) : List Value → List Obligation
  | [] => []
  | v :: vs => calls file s records v ++ argCalls file s records vs
termination_by values => sizeOf values

def fieldCalls (file : File) (s : Scope) (records : RecordScope) : List (Name × Value) → List Obligation
  | [] => []
  | (_, v) :: vs => calls file s records v ++ fieldCalls file s records vs
termination_by fields => sizeOf fields

def branchCalls (file : File) (s : Scope) (records : RecordScope) : ConditionalBranch Value → List Obligation
  | ⟨none, value⟩ => calls file s records value
  | ⟨some steps, value⟩ => bodyCalls file value s records steps
termination_by branch => sizeOf branch

def armCalls (file : File) (s : Scope) (records : RecordScope) : List (MatchArm Value) → List Obligation
  | [] => []
  | ⟨_, none, ret⟩ :: rest => calls file s records ret ++ armCalls file s records rest
  | ⟨_, some steps, ret⟩ :: rest => bodyCalls file ret s records steps ++ armCalls file s records rest
termination_by arms => sizeOf arms

def bodyCalls (file : File) (ret : Value) : Scope → RecordScope → List Step → List Obligation
  | s, records, [] => calls file s records ret
  | s, records, .bind n t v :: rest =>
    calls file s records v ++ bodyCalls file ret (bindLocal file s n t v) (bindRecord file s records n t v) rest
  | s, records, .call _ _ args :: rest => argCalls file s records args ++ bodyCalls file ret s records rest
  | s, records, .ask n _ _ _ args :: rest =>
    argCalls file s records args ++ bodyCalls file ret ((n.text, none) :: s) (updateRecord records n.text (fun _ => .unknown)) rest
termination_by _ _ steps => sizeOf ret + sizeOf steps
end

def testCalls (file : File) : Scope → RecordScope → List TestLine → List Obligation
  | _, _, [] => []
  | s, records, .bind n t v :: rest =>
    calls file s records v ++ testCalls file (bindLocal file s n t v) (bindRecord file s records n t v) rest
  | s, records, .run _ args :: rest => argCalls file s records args ++ testCalls file s records rest
  | s, records, .answer _ _ args v :: rest =>
    argCalls file s records args ++ calls file s records v ++ testCalls file s records rest

/-- A typed parameter starts within its declared integer representation. -/
def entryParameterBounds (file : File) (p : ParamDecl) : Option Bounds :=
  if intBacked file p.type.text then some (input (file.integerStorage p.type.text) []) else none

def entryScope (file : File) (params : List ParamDecl) : Scope :=
  params.map fun p => (p.name.text, entryParameterBounds file p)

def EntryInputs (file : File) : List ParamDecl → List Result → Prop
  | [], [] => True
  | p :: ps, r :: rs => (∀ b, entryParameterBounds file p = some b → b.contains r) ∧ EntryInputs file ps rs
  | _, _ => False

/-- Typed inputs establish the initial ranges, including the input used
by integer predicates before a function has any other evidence. -/
theorem entryScope_sound (file : File) (params : List ParamDecl) (args : List Result)
    (inputs : EntryInputs file params args) : Models (entryScope file params) (bindParams params args) := by
  induction params generalizing args with
  | nil =>
    cases args
    · exact empty_models
    · contradiction
  | cons p ps ih =>
    cases args with
    | nil => contradiction
    | cons r rs => exact (ih rs inputs.2).bind p.name.text inputs.1

/-- A contracted function starts with all its permitted integer inputs. Other
functions start from their parameter types. -/
def callerScope (file : File) (f : FnDecl) : Scope :=
  match !f.pre.isEmpty || f.post.any (·.fields.isNone), f.params with
  | true, [p] => [(p.name.text, some (input (file.integerStorage p.type.text) f.pre))]
  | true, _ => contractScope file f
  | _, _ => entryScope file f.params

/-- Without a numeric contract, well-represented inputs model the caller's starting scope. -/
theorem callerScope_typed_sound {file : File} {f : FnDecl} {args : List Result}
    (noPre : f.pre = []) (noNumericPost : f.post.any (·.fields.isNone) = false)
    (inputs : EntryInputs file f.params args) :
    Models (callerScope file f) (bindParams f.params args) := by
  simpa [callerScope, noPre, noNumericPost] using entryScope_sound file f.params args inputs

/-- Every admitted argument represents the bounds assumed inside its caller. -/
theorem callerScope_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (hp : f.params = [p]) (hc : c ∈ f.pre) {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x) :
    Models (callerScope file f) (bindParams f.params [.number x]) := by
  have nonempty : f.pre.isEmpty = false := by
    cases he : f.pre <;> simp_all
  simp only [callerScope, hp, nonempty, bindParams, Bool.not_false, Bool.true_or]
  exact empty_models.bind _ (by intro i hi; cases hi; exact input_contains hx)

/-- Visit every syntactic context in which a pure function can be called. -/
def obligations (file : File) : List Obligation :=
  file.decls.flatMap fun
    | .value v => calls file [] emptyRecords v.value
    | .fn f => bodyCalls file f.returnValue (callerScope file f) emptyRecords f.steps
    | .op { form := .defined _ a b body, .. } => calls file [(a.text, none), (b.text, none)] emptyRecords body
    | .test t => testCalls file [] emptyRecords t.lines
    | _ => []

/-- Project the visible names, respecting shadowing even by an unknown value. -/
def known (scope : Scope) : List (String × Bounds) :=
  (scope.map Prod.fst).eraseDups.filterMap fun name =>
    (scope.lookup name).join.map fun bounds => (name, bounds)

/-- Every displayed bound applies in every environment modeled by the scope. -/
theorem known_sound {scope : Scope} {env : Env} (hs : Models scope env)
    {name : String} {bounds : Bounds} (h : (name, bounds) ∈ known scope) :
    ∃ r, env.lookup name = some r ∧ bounds.contains r := by
  obtain ⟨key, _, hk⟩ := List.mem_filterMap.mp h
  cases hl : scope.lookup key with
  | none => simp [hl] at hk
  | some opt =>
    cases opt with
    | none => simp [hl] at hk
    | some b =>
      simp [hl] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simpa [hl] using hs key

def bodyFacts (file : File) (ret : Value) : Scope → List Step → List (Position × Scope)
  | s, [] => [(ret.position, s)]
  | s, .bind n t v :: rest =>
    (n.position, s) :: bodyFacts file ret (bindLocal file s n t v) rest
  | s, .call c _ _ :: rest => (c.position, s) :: bodyFacts file ret s rest
  | s, .ask n _ _ _ _ :: rest =>
    (n.position, s) :: bodyFacts file ret ((n.text, none) :: s) rest

def testFacts (file : File) : Scope → List TestLine → List (Position × Scope)
  | _, [] => []
  | s, .bind n t v :: rest =>
    (n.position, s) :: testFacts file (bindLocal file s n t v) rest
  | s, .run n _ :: rest => (n.position, s) :: testFacts file s rest
  | s, .answer n _ _ _ :: rest => (n.position, s) :: testFacts file s rest

/-- Visible ranges immediately before each function step, test step and return.
Bindings and platform answers are anchored at the name they introduce. -/
def facts (file : File) : List (Position × List (String × Bounds)) :=
  (file.decls.flatMap fun
    | .fn f => bodyFacts file f.returnValue (callerScope file f) f.steps
    | .test t => testFacts file [] t.lines
    | _ => []).map fun (pos, scope) => (pos, known scope)

/-- Mark the first token of the argument, including when a name resolves to
a different literal or an expression is outside this slice. -/
def firstToken : Value → String
  | .path n _ | .call n _ | .tag n _ => n.text
  | .number text _ => text
  | .binary _ left _ | .range left _ _ | .method left .. => firstToken left
  | .list .. => "["
  | .parts .. => "("
  | .text .. => "\""
  | .matchValue .. => "match"
  | .ifValue .. => "if"
  | .forValue .. => "for"

private def receiverFieldEstimate (file : File) (s : Scope) (records : RecordScope) (ty : String) (field : Name) :
    Value → Estimate
  | .path name parts =>
    if parts.isEmpty && (choiceOf? file ty name.text).isNone then
      if (s.lookup name.text).isSome then records name.text field else
      match file.values.find? (·.name.text == name.text) with
      | some v => literalFieldEstimate file [] v.type.text field v.value
      | none => .unknown
    else .unknown
  | .parts fields pos => literalFieldEstimate file s ty field (.parts fields pos)
  | _ => .unknown

private theorem receiverFieldEstimate_sound {file : File} {s : Scope} {env : Env} {ty : String}
    {records : RecordScope} {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : receiverFieldEstimate file s records ty field v = .known b) (hs : Models s env)
    (hr : RecordModels records env)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v <;> try simp only [receiverFieldEstimate, reduceCtorEq] at known
  case parts => exact literalFieldEstimate_sound (by simpa only [receiverFieldEstimate] using known) hs ev
  case path head parts =>
    cases parts with
    | cons p ps => simp [receiverFieldEstimate, literalFieldEstimate] at known
    | nil =>
      simp only [List.isEmpty_nil, Bool.true_and] at known
      split at known <;> try contradiction
      rename_i clear
      have noTag : choiceOf? file ty head.text = none := by simpa using clear
      split at known
      · obtain ⟨record, x, bound, projected, lo, hi⟩ := hr head.text field b known
        cases ev with
        | tagAlone tag => rw [noTag] at tag; contradiction
        | value _ absent _ _ _ => rw [bound] at absent; contradiction
        | param _ found path =>
          rw [bound] at found
          cases found
          simp only [Result.project, Option.some.injEq] at path
          cases path
          exact ⟨x, projected, lo, hi⟩
      rename_i notLocal
      have noLocal : s.lookup head.text = none := by
        cases h : s.lookup head.text with
        | none => rfl
        | some _ => simp only [h, Option.isSome_some, not_true_eq_false] at notLocal
      have noBinding : env.lookup head.text = none := by simpa [noLocal] using hs head.text
      split at known <;> try contradiction
      rename_i global selected
      cases ev with
      | tagAlone tag => rw [noTag] at tag; contradiction
      | param _ found _ => rw [noBinding] at found; contradiction
      | value _ _ found evaluated projected =>
        rw [selected] at found
        cases found
        simp only [Result.project, Option.some.injEq] at projected
        cases projected
        exact literalFieldEstimate_sound known empty_models evaluated

private def obligationEstimate (file : File) (o : Obligation) : Estimate :=
  let argument := estimateCall file o.scope o.type o.arg
  match o.receiver with
  | none => argument
  | some (receiver, ty, field) =>
    match receiverFieldEstimate file o.scope o.records ty field receiver, argument with
    | .known left, .known right => .known ⟨left.lo + right.lo, left.hi + right.hi⟩
    | .overflow op rep, _ | _, .overflow op rep => .overflow op rep
    | _, _ => .unknown

/-- No proof is a compile-time failure, distinct from a known false comparison. -/
def argumentOutcome (file : File) (o : Obligation) : Outcome :=
  let bad := fun (why : String) => Outcome.failed {
    id := ErrorId.K4, position := o.arg.position, found := Found.text (firstToken o.arg)
    message := s!"cannot establish `{describe o.pre}` for `{o.fn}`: {why}"
    fix := "pass a value known to meet the requirement or strengthen the caller’s requirement" }
  match obligationEstimate file o with
  | .unknown => bad "there is no known range that establishes the requirement"
  | .overflow op rep => .failed {
      id := .K6, position := op.position, found := .text op.op.symbol
      message := s!"`{op.op.symbol}` in the argument to `{o.fn}` may exceed the range of `{rep}`"
      fix := "restrict the inputs or change the arithmetic" }
  | .known b =>
    if b.evidence.proves o.pre then .proved b.evidence
    else bad s!"the known range is {b.lo} to {b.hi}"

def argumentCheck (file : File) (o : Obligation) : Check :=
  ⟨.requiresAtCall, o.fn, o.pre, o.arg.position, argumentOutcome file o⟩

def preChecks (file : File) : List Check :=
  (obligations file).map (argumentCheck file)

def preErrors (file : File) : List Error :=
  (preChecks file).filterMap Check.error?

/-- A successful call proves its requirement for every argument evaluation
represented by its scope. -/
theorem argumentCheck_sound {withMatch : Bool} (file : File) (o : Obligation)
    (h : (argumentCheck file o).error? = none) (ordinary : o.receiver = none) {env : Env} {r : Result}
    (hs : Models o.scope env) (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x := by
  change (argumentOutcome file o).error? = none at h
  unfold argumentOutcome at h
  dsimp only at h
  split at h
  · contradiction
  · contradiction
  · rename_i b ha
    split at h
    · rename_i hlo
      obtain ⟨x, hr, hloX, hhiX⟩ := estimateCall_sound hs _ (by simpa [obligationEstimate, ordinary] using ha) he
      exact ⟨x, hr, Evidence.proves_sound hlo (Bounds.evidence_contains hloX hhiX)⟩
    · contradiction

/-- Every proved sum obligation holds for the mathematical sum of the two evaluated operands. -/
theorem sumArgumentCheck_sound {withMatch : Bool} (file : File) (o : Obligation)
    (passed : (argumentCheck file o).error? = none)
    {receiver : Value} {ty : String} {field : Name}
    (sum : o.receiver = some (receiver, ty, field))
    {env : Env} {record argument : Result} (hs : Models o.scope env)
    (records : RecordModels o.records env)
    (left : SourceEvaluates file withMatch env receiver ty record)
    (right : SourceEvaluates file withMatch env o.arg o.type argument) :
    ∃ x y, record.project [field] = some (.number x) ∧ argument = .number y ∧ Holds o.pre (x + y) := by
  change (argumentOutcome file o).error? = none at passed
  unfold argumentOutcome at passed
  dsimp only at passed
  split at passed <;> try contradiction
  rename_i b known
  split at passed <;> try contradiction
  rename_i proves
  unfold obligationEstimate at known
  simp only [sum] at known
  generalize hl : receiverFieldEstimate file o.scope o.records ty field receiver = l at known
  generalize hr : estimateCall file o.scope o.type o.arg = r at known
  cases l <;> cases r <;> simp at known
  rename_i lb rb
  cases known
  obtain ⟨x, hx, loX, hiX⟩ := receiverFieldEstimate_sound hl hs records left
  obtain ⟨y, hy, loY, hiY⟩ := estimateCall_sound hs _ hr right
  exact ⟨x, y, hx, hy, Evidence.proves_sound proves
    (Bounds.evidence_contains (by dsimp; omega) (by dsimp; omega))⟩

/-- A successful file check contains no rejected obligation. -/
theorem obligation_passed (file : File) (ok : preErrors file = [])
    (o : Obligation) (mem : o ∈ obligations file) : (argumentCheck file o).error? = none := by
  have hm : argumentCheck file o ∈ preChecks file := List.mem_map.mpr ⟨o, mem, rfl⟩
  cases e : (argumentCheck file o).error? with
  | none => rfl
  | some err =>
    have := List.mem_filterMap.mpr ⟨_, hm, e⟩
    change err ∈ preErrors file at this
    rw [ok] at this
    contradiction

/-- Every collected call that passes meets its requirement for every evaluation
of its argument in an environment represented by its lexical scope. -/
theorem preconditions_sound {withMatch : Bool} (file : File) (ok : preErrors file = [])
    (o : Obligation) (mem : o ∈ obligations file) (ordinary : o.receiver = none) {env : Env} {r : Result}
    (hs : Models o.scope env) (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x := by
  exact argumentCheck_sound file o (obligation_passed file ok o mem) ordinary hs he

end Buttermilk.Verification
