import Buttermilk.Bounds

namespace Buttermilk.Verification

/-- A comparison whose outcome a branch knows. -/
structure BranchFact where
  type : String
  op : Op
  taken : Bool
  left : Value
  right : Value

/-- The comparison evaluates to the known outcome. -/
def BranchFact.Holds (fact : BranchFact) (file : File) (withMatch : Bool) (env : Env) : Prop :=
  ∃ a b, SourceEvaluates file withMatch env fact.left fact.type a ∧
    SourceEvaluates file withMatch env fact.right fact.type b ∧ fact.op.test a b = fact.taken

/-- Whether a branch that gives this number contradicts the outcome of the test on it. -/
private def contradicts (op : Op) (taken : Bool) (right : Value) : Value → Bool
  | .number digits _ =>
    match right with
    | .number limit _ => op.test (.number digits.toInt!) (.number limit.toInt!) != taken
    | _ => false
  | _ => false

/-- The comparisons that a selected branch settles. A joined condition is an `if` that
gives a number, so when one of its branches contradicts the outcome, the other ran:
after `and` holds both sides hold, and after `or` fails both sides fail. An `or` that
holds, or an `and` that fails, settles neither side. -/
def branchFacts (type : String) (op : Op) (taken : Bool) (right : Value) : Value → List BranchFact
  | .ifValue inner l r ty ⟨none, yes⟩ ⟨none, no⟩ position =>
    if contradicts op taken right no then
      branchFacts ty inner.op true r l ++ branchFacts type op taken right yes
    else if contradicts op taken right yes then
      branchFacts ty inner.op false r l ++ branchFacts type op taken right no
    else [⟨type, op, taken, .ifValue inner l r ty ⟨none, yes⟩ ⟨none, no⟩ position, right⟩]
  | left => [⟨type, op, taken, left, right⟩]
termination_by left => sizeOf left

private theorem contradicts_sound {file : File} {withMatch : Bool} {env : Env} {type : String}
    {op : Op} {taken : Bool} {right value : Value} {a b : Result}
    (ruled : contradicts op taken right value = true)
    (first : SourceEvaluates file withMatch env value type a)
    (second : SourceEvaluates file withMatch env right type b) : op.test a b ≠ taken := by
  unfold contradicts at ruled
  split at ruled <;> try contradiction
  split at ruled <;> try contradiction
  cases first
  cases second
  simpa using ruled

theorem branchFacts_sound {file : File} {withMatch : Bool} {env : Env} (left : Value)
    {type : String} {op : Op} {taken : Bool} {right : Value} {a b : Result}
    (first : SourceEvaluates file withMatch env left type a)
    (second : SourceEvaluates file withMatch env right type b) (decision : op.test a b = taken) :
    ∀ fact ∈ branchFacts type op taken right left, fact.Holds file withMatch env := by
  fun_induction branchFacts type op taken right left generalizing a b with
  | case1 type op taken right inner l r ty yes no position ruled inside after =>
    cases first with
    | ifValue _ evalL evalR body =>
      dsimp only at body
      split at body
      · rename_i holds
        cases body with
        | ret value =>
          intro fact member
          rcases List.mem_append.mp member with member | member
          · exact inside evalL evalR holds fact member
          · exact after value second decision fact member
      · cases body with
        | ret value => exact absurd decision (contradicts_sound ruled value second)
  | case2 type op taken right inner l r ty yes no position _ ruled inside after =>
    cases first with
    | ifValue _ evalL evalR body =>
      dsimp only at body
      split at body
      · cases body with
        | ret value => exact absurd decision (contradicts_sound ruled value second)
      · rename_i fails
        cases body with
        | ret value =>
          intro fact member
          rcases List.mem_append.mp member with member | member
          · exact inside evalL evalR (by simpa using fails) fact member
          · exact after value second decision fact member
  | case3 | case4 =>
    intro fact member
    cases List.mem_singleton.mp member
    exact ⟨a, b, first, second, decision⟩

/-- Learn every fact of a branch. The second pass lets an earlier fact use what a
later one established, so the order in which a condition is written does not matter. -/
def learn {σ : Type} (step : σ → BranchFact → σ) (facts : List BranchFact) (start : σ) : σ :=
  (facts ++ facts).foldl step start

theorem learn_sound {σ : Type} {step : σ → BranchFact → σ} {facts : List BranchFact} {start : σ}
    {holds : BranchFact → Prop} {models : σ → Prop} (known : ∀ fact ∈ facts, holds fact)
    (initial : models start) (sound : ∀ s fact, models s → holds fact → models (step s fact)) :
    models (learn step facts start) := by
  have all : ∀ fact ∈ facts ++ facts, holds fact := by
    intro fact member
    exact known fact (by simpa using member)
  unfold learn
  generalize facts ++ facts = list at all
  induction list generalizing start with
  | nil => exact initial
  | cons fact rest ih =>
    exact ih (sound _ _ initial (all fact (by simp))) (fun f m => all f (by simp [m]))

/-- Intersect the previous interval with the condition that selected this branch. An
excluded number moves an endpoint only when it is that endpoint. -/
def narrow (bounds : Bounds) (op : Op) (taken : Bool) (limit : Int) : Bounds :=
  match op, taken with
  | .less, true | .greaterEqual, false => ⟨bounds.lo, min bounds.hi (limit - 1)⟩
  | .lessEqual, true | .greater, false => ⟨bounds.lo, min bounds.hi limit⟩
  | .greater, true | .lessEqual, false => ⟨max bounds.lo (limit + 1), bounds.hi⟩
  | .greaterEqual, true | .less, false => ⟨max bounds.lo limit, bounds.hi⟩
  | .equal, true | .notEqual, false => ⟨max bounds.lo limit, min bounds.hi limit⟩
  | .notEqual, true | .equal, false =>
    ⟨if bounds.lo = limit then limit + 1 else bounds.lo, if bounds.hi = limit then limit - 1 else bounds.hi⟩
  | _, _ => bounds

theorem narrow_contains {bounds : Bounds} {op : Op} {taken : Bool} {limit x : Int}
    (lo : bounds.lo ≤ x) (hi : x ≤ bounds.hi)
    (decision : op.test (.number x) (.number limit) = taken) :
    (narrow bounds op taken limit).contains (.number x) := by
  refine ⟨x, rfl, ?_, ?_⟩ <;>
    cases op <;> cases taken <;> simp [narrow, Op.test] at decision ⊢ <;> (repeat' split) <;> omega

def reversed : Op → Op
  | .less => .greater
  | .lessEqual => .greaterEqual
  | .greater => .less
  | .greaterEqual => .lessEqual
  | op => op

private theorem reversed_comparison (op : Op) : (reversed op).isComparison = op.isComparison := by
  cases op <;> rfl

theorem reversed_test {op : Op} (compares : op.isComparison = true) (a b : Result) :
    (reversed op).test b a = op.test a b := by
  cases op <;> simp [Op.isComparison, Op.isOrdering, Op.isEquality] at compares <;> cases a <;> cases b <;>
    first
    | rfl
    | simp only [reversed, Op.test]; exact Bool.beq_comm
    | simp only [reversed, Op.test]; exact Bool.and_comm _ _
    | simp only [reversed, Op.test, bne]; exact congrArg _ Bool.beq_comm

private def refineName (file : File) (scope : Scope) (name : Name) (type : String)
    (op : Op) (taken : Bool) (digits : String) : Scope :=
  if op.isComparison && intBacked file type then
    match (scope.lookup name.text).join with
    | some bounds => (name.text, some (narrow bounds op taken digits.toInt!)) :: scope
    | none => scope
  else scope

private def refineCompared (file : File) (scope : Scope) (type : String) (op : Op) (taken : Bool)
    (left right : Value) : Scope :=
  match left, right with
  | .path name [], .number digits _ => refineName file scope name type op taken digits
  | .number digits _, .path name [] => refineName file scope name type (reversed op) taken digits
  | _, _ => scope

/-- Keep evidence local to a branch. The other endpoint comes from an existing
interval, so an unknown local never gains a fabricated integer range. -/
def refineBranch (file : File) (scope : Scope) (type : String) (op : Op) (taken : Bool)
    (left right : Value) : Scope :=
  learn (fun s f => refineCompared file s f.type f.op f.taken f.left f.right)
    (branchFacts type op taken right left) scope

private theorem integer_has_no_choice {file : File} {type : String}
    (numeric : intBacked file type = true) (name : String) : choiceOf? file type name = none := by
  unfold intBacked at numeric
  unfold choiceOf?
  split at numeric <;> simp_all

private theorem refineName_sound {file : File} {scope : Scope} {env : Env} {name : Name}
    {type : String} {op : Op} {taken : Bool} {digits : String} {position : Position}
    {withMatch : Bool} {a b : Result} (models : Models scope env)
    (named : SourceEvaluates file withMatch env (.path name []) type a)
    (literal : SourceEvaluates file withMatch env (.number digits position) type b)
    (decision : op.test a b = taken) :
    Models (refineName file scope name type op taken digits) env := by
  unfold refineName
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    have numeric := ok.2
    cases lookup : scope.lookup name.text with
    | none => simpa [lookup] using models
    | some entry =>
      cases entry with
      | none => simpa [lookup] using models
      | some bounds =>
        have model := models name.text
        simp only [Models, lookup] at model
        obtain ⟨value, runtime, x, rfl, lo, hi⟩ := model
        have evaluated : a = .number x := by
          cases named with
          | tagAlone tag => rw [integer_has_no_choice numeric] at tag; contradiction
          | param _ found project _ =>
            rw [runtime] at found
            cases found
            simpa [Result.project] using project.symm
          | value _ missing _ _ _ _ => rw [runtime] at missing; contradiction
        cases literal
        simp only [lookup, Option.join_some]
        intro key
        by_cases same : key = name.text
        · subst key
          simpa using Exists.intro (.number x) ⟨runtime, narrow_contains lo hi (evaluated ▸ decision)⟩
        · have different : (key == name.text) = false := by simpa using same
          simpa [List.lookup_cons, different] using models key
  · exact models

private theorem refineCompared_sound {file : File} {scope : Scope} {env : Env} {type : String}
    {op : Op} {taken : Bool} {left right : Value} {withMatch : Bool} {a b : Result}
    (models : Models scope env) (first : SourceEvaluates file withMatch env left type a)
    (second : SourceEvaluates file withMatch env right type b) (decision : op.test a b = taken) :
    Models (refineCompared file scope type op taken left right) env := by
  unfold refineCompared
  split
  · exact refineName_sound models first second decision
  · by_cases compares : op.isComparison = true
    · exact refineName_sound models second first ((reversed_test compares a b).trans decision)
    · have other : op.isComparison = false := by simpa using compares
      simpa [refineName, reversed_comparison, other] using models
  · exact models

/-- Evaluating a condition and taking a branch establishes its refined scope. -/
theorem refineBranch_sound {file : File} {scope : Scope} {env : Env} {type : String}
    {op : Op} {taken : Bool} {left right : Value} {withMatch : Bool} {a b : Result}
    (models : Models scope env) (first : SourceEvaluates file withMatch env left type a)
    (second : SourceEvaluates file withMatch env right type b) (decision : op.test a b = taken) :
    Models (refineBranch file scope type op taken left right) env :=
  learn_sound (models := fun s => Models s env) (branchFacts_sound left first second decision) models
    fun _ _ models ⟨_, _, first, second, decision⟩ => refineCompared_sound models first second decision

/-- The declared types of visible bindings that can supply a field guard. -/
abbrev GuardScope := List (String × String)

def GuardModels (guards : GuardScope) (env : Env) : Prop :=
  ∀ name ty, guards.lookup name = some ty → ∃ value, env.lookup name = some value

theorem GuardModels.bind {guards : GuardScope} {env : Env} (model : GuardModels guards env)
    (name ty : String) (value : Result) :
    GuardModels ((name, ty) :: guards) ((name, value) :: env) := by
  intro root type found
  by_cases same : root = name
  · subst root
    exact ⟨value, by simp⟩
  · have different : (root == name) = false := by simpa using same
    obtain ⟨r, lookup⟩ := model root type (by simpa [List.lookup_cons, different] using found)
    exact ⟨r, by simpa [List.lookup_cons, different] using lookup⟩

def parameterGuards (params : List ParamDecl) : GuardScope :=
  params.map fun p => (p.name.text, p.type.text)

theorem parameterGuards_sound {file : File} :
    ∀ {params args}, ShapeArgs file args params → GuardModels (parameterGuards params) (bindParams params args)
  | [], [], .nil => by intro name ty found; simp [parameterGuards] at found
  | _ :: _, _ :: _, .cons _ rest => (parameterGuards_sound rest).bind _ _ _

theorem emptyGuardModels (env : Env) : GuardModels [] env := by
  intro name ty found
  simp at found

/-- A field's representation can be used at a checked read of that field. -/
private def guardFallback (file : File) (guards : GuardScope) (ty : String) : FieldScope :=
  fun root parts => do
    let record ← guards.lookup root
    if followParts file record (parts.map fun name => ⟨name, ⟨0, 0⟩⟩) == some ty &&
        file.storedPrimitive ty == "long" then
      some ⟨longMin, longMax⟩
    else none

private def refineField (fields fallback : FieldScope) (name : Name) (parts : List Name)
    (op : Op) (taken : Bool) (digits : String) : FieldScope :=
  fun root path =>
    if root = name.text ∧ path = parts.map Name.text then
      ((fields root path).orElse fun _ => fallback root path).map fun b => narrow b op taken digits.toInt!
    else fields root path

private def refineComparedFields (fields : FieldScope) (op : Op) (taken : Bool)
    (left right : Value) (fallback : FieldScope) : FieldScope :=
  match left, right with
  | .path name (field :: rest), .number digits _ =>
    if op.isComparison then refineField fields fallback name (field :: rest) op taken digits else fields
  | .number digits _, .path name (field :: rest) =>
    if op.isComparison then refineField fields fallback name (field :: rest) (reversed op) taken digits else fields
  | _, _ => fields

/-- Narrow the record fields that the comparisons behind a selected branch mention. -/
def refineBranchFields (fields : FieldScope) (type : String) (op : Op) (taken : Bool)
    (left right : Value) : FieldScope :=
  learn (fun s f => refineComparedFields s f.op f.taken f.left f.right noFields)
    (branchFacts type op taken right left) fields

private theorem refineField_sound {file : File} {fields fallback : FieldScope} {env : Env} {name : Name}
    {field : Name} {rest : List Name} {type : String} {op : Op} {taken : Bool}
    {digits : String} {pos : Position} {withMatch : Bool} {a b : Result}
    (models : FieldModels fields env)
    (defaults : ∀ prior, fallback name.text ((field :: rest).map Name.text) = some prior →
      ∃ record x, env.lookup name.text = some record ∧
        (∀ parts : List Name, parts.map Name.text = (field :: rest).map Name.text →
          record.project parts = some (.number x)) ∧ prior.lo ≤ x ∧ x ≤ prior.hi)
    (first : SourceEvaluates file withMatch env (.path name (field :: rest)) type a)
    (second : SourceEvaluates file withMatch env (.number digits pos) type b)
    (decision : op.test a b = taken) :
    FieldModels (refineField fields fallback name (field :: rest) op taken digits) env := by
  intro root path bounds known
  unfold refineField at known
  split at known
  · rename_i same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨prior, found, rfl⟩ := Option.map_eq_some_iff.mp known
    have priorModel : ∃ record x, env.lookup name.text = some record ∧
        (∀ parts : List Name, parts.map Name.text = (field :: rest).map Name.text →
          record.project parts = some (.number x)) ∧ prior.lo ≤ x ∧ x ≤ prior.hi := by
      cases existing : fields name.text (field.text :: rest.map Name.text) with
      | none => exact defaults _ (by simpa [existing] using found)
      | some b =>
        simp [existing] at found
        subst b
        exact models _ _ _ existing
    obtain ⟨record, x, lookup, projected, lo, hi⟩ := priorModel
    have evaluated : a = .number x := by
      cases first with
      | param _ seen actual _ =>
        rw [lookup] at seen
        cases seen
        exact Option.some.inj (actual.symm.trans (projected _ rfl))
      | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
    cases second
    obtain ⟨y, same, lower, upper⟩ := narrow_contains lo hi (evaluated ▸ decision)
    cases same
    exact ⟨record, x, lookup, projected, lower, upper⟩
  · exact models _ _ _ known

theorem refineBranchFields_sound {file : File} {fields : FieldScope} {env : Env} {type : String}
    {op : Op} {taken : Bool} {left right : Value} {withMatch : Bool} {a b : Result}
    (models : FieldModels fields env) (first : SourceEvaluates file withMatch env left type a)
    (second : SourceEvaluates file withMatch env right type b) (decision : op.test a b = taken) :
    FieldModels (refineBranchFields fields type op taken left right) env := by
  refine learn_sound (models := fun s => FieldModels s env) (branchFacts_sound left first second decision) models ?_
  intro fields fact models ⟨a, b, first, second, decision⟩
  unfold refineComparedFields
  split
  · rename_i leftShape rightShape
    rw [leftShape] at first
    rw [rightShape] at second
    split
    · exact refineField_sound models (FieldModels.nil env _ _) first second decision
    · exact models
  · rename_i leftShape rightShape
    rw [leftShape] at first
    rw [rightShape] at second
    split
    · exact refineField_sound models (FieldModels.nil env _ _) second first
        ((reversed_test (by assumption) a b).trans decision)
    · exact models
  · exact models

def refineTypedBranchFields (file : File) (guards : GuardScope) (fields : FieldScope)
    (type : String) (op : Op) (taken : Bool) (left right : Value) : FieldScope :=
  learn (fun s f => refineComparedFields s f.op f.taken f.left f.right (guardFallback file guards f.type))
    (branchFacts type op taken right left) fields

private theorem guardFallback_sound {file : File} {guards : GuardScope} {env : Env} {name field : Name}
    {rest : List Name} {type : String} {withMatch : Bool} {a : Result} {prior : Bounds}
    (models : GuardModels guards env)
    (first : SourceEvaluates file withMatch env (.path name (field :: rest)) type a)
    (found : guardFallback file guards type name.text ((field :: rest).map Name.text) = some prior) :
    ∃ record x, env.lookup name.text = some record ∧
      (∀ parts : List Name, parts.map Name.text = (field :: rest).map Name.text →
        record.project parts = some (.number x)) ∧ prior.lo ≤ x ∧ x ≤ prior.hi := by
  unfold guardFallback at found
  obtain ⟨recordType, named, found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try contradiction
  rename_i typed
  simp only [Bool.and_eq_true, beq_iff_eq] at typed
  cases found
  obtain ⟨record, lookup⟩ := models _ _ named
  have stored : ∃ t rep, file.typeNamed? type = some t ∧ t.body = .stored rep ∧ rep.text = "long" := by
    have primitive := typed.2
    unfold File.storedPrimitive at primitive
    split at primitive <;> simp_all
  obtain ⟨t, rep, declared, representation, wide⟩ := stored
  cases first with
  | param _ seen projected admitted =>
    rw [lookup] at seen
    cases seen
    cases a <;> simp [admitsResult, declared, representation, storedNumberAdmitted, wide] at admitted
    case number x =>
      exact ⟨record, x, lookup, fun parts same =>
        (projectNames same).trans projected, admitted.2.1, admitted.2.2⟩
  | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction

theorem refineTypedBranchFields_sound {file : File} {guards : GuardScope} {fields : FieldScope}
    {env : Env} {type : String} {op : Op} {taken : Bool} {left right : Value}
    {withMatch : Bool} {a b : Result}
    (models : FieldModels fields env) (defaults : GuardModels guards env)
    (first : SourceEvaluates file withMatch env left type a)
    (second : SourceEvaluates file withMatch env right type b) (decision : op.test a b = taken) :
    FieldModels (refineTypedBranchFields file guards fields type op taken left right) env := by
  refine learn_sound (models := fun s => FieldModels s env) (branchFacts_sound left first second decision) models ?_
  intro fields fact models ⟨a, b, first, second, decision⟩
  unfold refineComparedFields
  split
  · rename_i leftShape rightShape
    rw [leftShape] at first
    rw [rightShape] at second
    split
    · exact refineField_sound models (fun _ h => guardFallback_sound defaults first h) first second decision
    · exact models
  · rename_i leftShape rightShape
    rw [leftShape] at first
    rw [rightShape] at second
    split
    · exact refineField_sound models (fun _ h => guardFallback_sound defaults second h)
        second first ((reversed_test (by assumption) a b).trans decision)
    · exact models
  · exact models

end Buttermilk.Verification
