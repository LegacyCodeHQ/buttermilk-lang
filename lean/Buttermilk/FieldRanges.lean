import Buttermilk.CallEstimate
import Buttermilk.FieldAddition
import Buttermilk.ParameterContracts
import Buttermilk.VerificationCheck

/-! A clause on a record's integer field compared with a literal (notebook:
reference/verification, "A field's range"): `requires square.side >= 0` bounds a
parameter's field inside the body, and `ensures result.side >= 1` bounds a field
of the result. -/

namespace Buttermilk.Verification

/-- The requirements on one field of one parameter. -/
def fieldPre (f : FnDecl) (root : String) (path : List String) : List Predicate :=
  f.pre.filter fun c => c.subject.text == root && c.fieldLiteral.isNone &&
    c.field.any (fun head => (head :: c.fieldTail).map Name.text == path)

/-- What a function knows of its parameters' fields: the values their requirements
admit, within the field type's range. -/
def paramFields (file : File) (f : FnDecl) : FieldScope := fun root field =>
  match fieldPre f root field with
  | [] => none
  | c :: _ => (requirementFieldType file f.params c).map fun ty => paramInput file ty (fieldPre f root field)

/-- Arguments a caller may pass: each field a requirement names is an integer of its
field type, in that type's range, and meets every requirement on it. -/
def FieldArgsAdmitted (file : File) (f : FnDecl) (env : Env) : Prop :=
  ∀ root field c rest ty, fieldPre f root field = c :: rest → requirementFieldType file f.params c = some ty →
    ∃ record x, env.lookup root = some record ∧
      (∀ parts : List Name, parts.map Name.text = field → record.project parts = some (.number x)) ∧
      Admitted (file.integerStorage ty) (fieldPre f root field) x ∧ InTypeRange file ty x

theorem paramFields_sound {file : File} {f : FnDecl} {env : Env} (h : FieldArgsAdmitted file f env) :
    FieldModels (paramFields file f) env := by
  intro root field b known
  unfold paramFields at known
  cases hp : fieldPre f root field with
  | nil => simp [hp] at known
  | cons c rest =>
    rw [hp] at known
    cases ht : requirementFieldType file f.params c with
    | none => simp [ht] at known
    | some ty =>
      simp only [ht, Option.map_some, Option.some.injEq] at known
      subst known
      obtain ⟨record, x, found, projected, admitted, inRange⟩ := h root field c rest ty hp ht
      rw [hp] at admitted
      obtain ⟨n, hn, lo, hi⟩ := paramInput_contains admitted inRange
      injection hn with hn
      subst hn
      exact ⟨record, x, found, projected, lo, hi⟩

theorem shapedParameter {file : File} {root : String} :
    ∀ {params args p}, ShapeArgs file args params →
      params.find? (·.name.text == root) = some p →
      ∃ r, (bindParams params args).lookup root = some r ∧ HasShape file r p.type.text
  | _, _, _, .nil, found => by simp at found
  | _, _, _, @ShapeArgs.cons _ _ _ param _ head tail, found => by
    simp only [List.find?_cons] at found
    split at found
    · rename_i same
      cases found
      exact ⟨_, by simpa [bindParams, beq_iff_eq.mp same], head⟩
    · rename_i different
      obtain ⟨r, lookup, shape⟩ := shapedParameter tail found
      have skipped : (root == param.name.text) = false := by simpa [BEq.comm] using different
      exact ⟨r, by simpa [bindParams, List.lookup_cons, skipped] using lookup, shape⟩

def longParameterFields (file : File) (params : List ParamDecl) : FieldScope :=
  fun root path => do
    let p ← params.find? (·.name.text == root)
    let ty ← followParts file p.type.text (path.map fun text => ⟨text, ⟨0, 0⟩⟩)
    if file.storedPrimitive ty == "long" then some ⟨longMin, longMax⟩ else none

theorem longParameterFields_sound {file : File} {params : List ParamDecl} {args : List Result}
    (listOK : ListOK file) (shapes : ShapeArgs file args params) :
    FieldModels (longParameterFields file params) (bindParams params args) := by
  intro root path b known
  unfold longParameterFields at known
  obtain ⟨p, found, known⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨ty, follows, known⟩ := Option.bind_eq_some_iff.mp known
  split at known <;> try contradiction
  rename_i stored
  cases known
  obtain ⟨record, lookup, shape⟩ := shapedParameter shapes found
  obtain ⟨value, projected, typed⟩ :=
    project_shape file listOK _ record p.type.text ty shape follows
  have source : ∃ t rep, file.typeNamed? ty = some t ∧ t.body = .stored rep ∧ rep.text = "long" := by
    unfold File.storedPrimitive at stored
    split at stored <;> simp_all
  obtain ⟨t, rep, named, representation, long⟩ := source
  have number : ∃ x, value = .number x ∧ InSignedLong x := by
    cases typed <;> simp_all [File.rangeItem?, storedNumberAdmitted]
    obtain ⟨label, body, limits, unordered, mapItems⟩ := t
    cases body <;> simp_all
  obtain ⟨x, rfl, fits⟩ := number
  exact ⟨record, x, lookup, fun _ same =>
    (projectNames (same.trans (by simp [Function.comp_def]))).trans projected, fits.1, fits.2⟩

def unknownParamScope (params : List ParamDecl) : Scope :=
  params.map fun p => (p.name.text, none)

theorem unknownParamScope_sound {file : File} :
    ∀ {params : List ParamDecl} {args : List Result},
      ShapeArgs file args params → Models (unknownParamScope params) (bindParams params args)
  | [], [], .nil => empty_models
  | _ :: _, _ :: _, .cons _ rest =>
    (unknownParamScope_sound rest).bind _ (by intro b hb; contradiction)

def hasLongFieldGuard (file : File) : Value → Bool
  | .ifValue op left right ty yes no _ =>
    ((branchFacts ty op.op true right left ++ branchFacts ty op.op false right left).any fun fact =>
      fact.op.isComparison && file.storedPrimitive fact.type == "long" &&
      (match fact.left, fact.right with
       | .path _ (_ :: _), .number .. | .number .., .path _ (_ :: _) => true
       | _, _ => false)) ||
      hasLongFieldGuard file yes.result || hasLongFieldGuard file no.result
  | _ => false

private def bodyHasLongFieldGuard (file : File) (f : FnDecl) : Bool :=
  hasLongFieldGuard file f.returnValue || f.steps.any fun
    | .bind _ _ v => hasLongFieldGuard file v
    | _ => false

/-- A guarded record return starts with its stated requirements and the
representation of long fields. -/
def guardedReturnFields (file : File) (f : FnDecl) : FieldScope :=
  if bodyHasLongFieldGuard file f then
    fun root path => (paramFields file f root path).orElse fun _ => longParameterFields file f.params root path
  else paramFields file f

theorem guardedReturnFields_sound {file : File} {f : FnDecl} {args : List Result}
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (admitted : FieldArgsAdmitted file f (bindParams f.params args)) :
    FieldModels (guardedReturnFields file f) (bindParams f.params args) := by
  unfold guardedReturnFields
  split
  · intro root path b known
    cases previous : paramFields file f root path with
    | none => exact longParameterFields_sound listOK shapes root path b (by simpa [previous] using known)
    | some bounds => exact paramFields_sound admitted root path b (by simpa [previous] using known)
  · exact paramFields_sound admitted

/-- The range of a record type's field, when the field's type has one. -/
def recordFieldRange (file : File) (ty field : String) : Option Bounds :=
  match file.typeNamed? ty with
  | some t =>
    match t.body with
    | .parts ps => (ps.find? (·.name.text == field)).bind fun p => typeRange file p.type.text
    | _ => none
  | none => none

private theorem admitsParts_lookup {file : File} {field : String} {p : PartDecl} :
    ∀ {ps : List PartDecl} {fields : List (String × Result)},
      admitsParts file ps fields = true → ps.find? (·.name.text == field) = some p →
      ∃ v, fields.lookup field = some v ∧ admitsResult file p.type.text v = true
  | [], _, _, found => by simp at found
  | _ :: _, [], admitted, _ => by simp [admitsParts] at admitted
  | q :: qs, (n, r) :: rest, admitted, found => by
    simp only [admitsParts, Bool.and_eq_true, beq_iff_eq] at admitted
    obtain ⟨⟨named, here⟩, later⟩ := admitted
    by_cases same : q.name.text = field
    · simp only [List.find?_cons, same, beq_self_eq_true, Option.some.injEq] at found
      subst found
      exact ⟨r, by simp [named, same], here⟩
    · have skip : (q.name.text == field) = false := beq_eq_false_iff_ne.mpr same
      simp only [List.find?_cons, skip] at found
      obtain ⟨v, lookup, admits⟩ := admitsParts_lookup later found
      have other : (field == n) = false := beq_eq_false_iff_ne.mpr fun h => same (named ▸ h.symm)
      exact ⟨v, by simpa only [List.lookup_cons, other] using lookup, admits⟩

private theorem admits_number_range {file : File} {ty : String} {v : Result} {rb : Bounds}
    (admitted : admitsResult file ty v = true) (ranged : typeRange file ty = some rb) :
    ∃ x, v = .number x ∧ rb.lo ≤ x ∧ x ≤ rb.hi := by
  unfold typeRange at ranged
  cases ht : file.typeNamed? ty with
  | none => simp [ht] at ranged
  | some t =>
    simp only [ht] at ranged
    cases hb : t.body with
    | stored rep =>
      cases hl : t.limits with
      | none => simp [hb, hl] at ranged
      | some ends =>
        obtain ⟨lo, hi⟩ := ends
        simp only [hb, hl] at ranged
        split at ranged
        · contradiction
        · rename_i notString
          cases ranged
          unfold admitsResult at admitted
          simp only [ht, hb] at admitted
          cases v with
          | number n =>
            have admitted := storedNumberAdmitted_declared admitted
            simp only [TypeDecl.admits, hl, Bool.and_eq_true, decide_eq_true_eq] at admitted
            exact ⟨n, rfl, by dsimp; omega, by dsimp; omega⟩
          | _ => simp_all
    | _ => simp [hb] at ranged

/-- A record in its type's range has each ranged field in that field type's range. -/
theorem recordFieldRange_sound {file : File} {ty field : String} {r : Result} {rb : Bounds}
    (admitted : admitsResult file ty r = true) (ranged : recordFieldRange file ty field = some rb) :
    ∃ x, (∀ part : Name, part.text = field → r.project [part] = some (.number x)) ∧ rb.lo ≤ x ∧ x ≤ rb.hi := by
  unfold recordFieldRange at ranged
  cases ht : file.typeNamed? ty with
  | none => simp [ht] at ranged
  | some t =>
    simp only [ht] at ranged
    cases hb : t.body with
    | parts ps =>
      simp only [hb] at ranged
      cases hp : ps.find? (·.name.text == field) with
      | none => simp [hp] at ranged
      | some p =>
        simp only [hp, Option.bind_some] at ranged
        unfold admitsResult at admitted
        simp only [ht, hb] at admitted
        cases r with
        | parts fields =>
          obtain ⟨v, lookup, admits⟩ := admitsParts_lookup admitted hp
          obtain ⟨x, rfl, lo, hi⟩ := admits_number_range admits ranged
          exact ⟨x, fun part same => by simp [Result.project, same, lookup], lo, hi⟩
        | _ => simp at admitted
    | _ => simp [hb] at ranged

/-- A name or part read at a record type is in its range. -/
theorem path_admits {file : File} {withMatch : Bool} {env : Env} {head : Name} {parts : List Name}
    {ty field : String} {r : Result} {rb : Bounds} (ranged : recordFieldRange file ty field = some rb)
    (ev : SourceEvaluates file withMatch env (.path head parts) ty r) : admitsResult file ty r = true := by
  cases ev with
  | param _ _ _ admits => exact admits
  | value _ _ _ _ _ admits => exact admits
  | tagAlone choice =>
    unfold recordFieldRange at ranged
    unfold choiceOf? at choice
    cases ht : file.typeNamed? ty with
    | none => simp [ht] at ranged
    | some t =>
      obtain ⟨tn, body, limits, unordered, mapItems⟩ := t
      cases body <;> simp_all

/-- Narrow what is known of an argument's field to the field type's range, for a
name or part, which is read in its type's range. -/
def fieldWithType (file : File) (ty : String) (field : Name) : Value → Estimate → Estimate
  | .path .., e =>
    match recordFieldRange file ty field.text, e with
    | some rb, .known b => .known ⟨max b.lo rb.lo, min b.hi rb.hi⟩
    | some rb, .unknown => .known rb
    | _, e => e
  | _, e => e

theorem fieldWithType_sound {file : File} {ty : String} {field : Name} {v : Value} {e : Estimate}
    {b : Bounds} {r : Result} {withMatch : Bool} {env : Env}
    (base : ∀ b, e = .known b → ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi)
    (ev : SourceEvaluates file withMatch env v ty r) (known : fieldWithType file ty field v e = .known b) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v
  case path head parts =>
    unfold fieldWithType at known
    cases hr : recordFieldRange file ty field.text with
    | none => simp only [hr] at known; exact base b known
    | some rb =>
      obtain ⟨x, projected, lo, hi⟩ := recordFieldRange_sound (path_admits hr ev) hr
      have hx := projected field rfl
      cases e with
      | known eb =>
        simp only [hr, Estimate.known.injEq] at known
        subst known
        obtain ⟨y, hy, l1, h1⟩ := base eb rfl
        rw [hx] at hy
        cases hy
        exact ⟨x, hx, by dsimp; omega, by dsimp; omega⟩
      | unknown => simp only [hr, Estimate.known.injEq] at known; subst known; exact ⟨x, hx, lo, hi⟩
      | overflow => simp [hr] at known
  all_goals (simp only [fieldWithType] at known; exact base b known)

def literalPathEstimate (file : File) (s : Scope) :
    List Name → String → Value → Estimate
  | [], ty, v => estimateCall file s ty v
  | part :: rest, ty, .parts fields _ =>
    match fieldInitializer part.text fields (file.partTypes ty) with
    | some (fieldType, initializer) => literalPathEstimate file s rest fieldType initializer
    | none => .unknown
  | _ :: _, _, _ => .unknown

theorem literalPathEstimate_sound {file : File} {s : Scope} {env : Env} {withMatch : Bool}
    (hs : Models s env) :
    ∀ {parts ty v b r}, literalPathEstimate file s parts ty v = .known b →
      SourceEvaluates file withMatch env v ty r →
      ∃ x, r.project parts = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi
  | [], _, v, _, _, known, ev => by
    obtain ⟨x, rfl, lo, hi⟩ := estimateCall_sound hs v known ev
    exact ⟨x, rfl, lo, hi⟩
  | part :: rest, ty, v, b, r, known, ev => by
    cases v <;> try contradiction
    case parts fields _ =>
      simp only [literalPathEstimate] at known
      split at known <;> try contradiction
      rename_i fieldType value found
      cases ev with
      | parts computed =>
        obtain ⟨initial, lookup, evaluates⟩ := fieldInitializer_sound found computed
        obtain ⟨x, projected, lo, hi⟩ := literalPathEstimate_sound hs known evaluates
        exact ⟨x, by simp [Result.project, lookup, projected], lo, hi⟩

/-- A nested field requirement uses the literal's actual field or the declared
range of the field reached by the path. -/
def nestedFieldEstimate (file : File) (s : Scope) (parts : List Name) (ty : String) (v : Value) : Estimate :=
  match literalPathEstimate file s parts ty v with
  | .unknown =>
    match (followParts file ty parts).bind (typeRange file) with
    | some b => .known b
    | none => .unknown
  | other => other

theorem nestedFieldEstimate_sound {file : File} {s : Scope} {env : Env} {parts : List Name} {ty : String}
    {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : nestedFieldEstimate file s parts ty v = .known b) (hs : Models s env)
    (he : SourceEvaluates file withMatch env v ty r) (listOK : ListOK file) (shape : HasShape file r ty) :
    ∃ x, r.project parts = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases estimated : literalPathEstimate file s parts ty v with
  | overflow => simp [nestedFieldEstimate, estimated] at known
  | known x =>
    simp [nestedFieldEstimate, estimated] at known
    subst x
    exact literalPathEstimate_sound hs estimated he
  | unknown =>
    simp only [nestedFieldEstimate, estimated] at known
    cases type : followParts file ty parts with
    | none => simp [type] at known
    | some target =>
      cases range : typeRange file target with
      | none => simp [type, range] at known
      | some rb =>
        simp [type, range] at known
        subst rb
        obtain ⟨r', projected, actual⟩ := project_shape file listOK parts r ty target shape type
        obtain ⟨x, rfl, lo, hi⟩ := admits_number_range (shape_admits actual) range
        exact ⟨x, projected, lo, hi⟩

private def resultFieldAtom (file : File) (s : Scope) (fields : FieldScope) (ty : String) (field : Name) : Value → Estimate
  | .parts inits _ =>
    match fieldInitializer field.text inits (file.partTypes ty) with
    | some (fieldType, value) => estimateCallIn file s fields fieldType value
    | none => .unknown
  | .path n [] =>
    if (choiceOf? file ty n.text).isNone then
      match fields n.text [field.text] with
      | some b => .known b
      | none => .unknown
    else .unknown
  | _ => .unknown

private theorem resultFieldAtom_sound {file : File} {s : Scope} {fields : FieldScope} {env : Env} {ty : String}
    {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (hs : Models s env) (hf : FieldModels fields env) (known : resultFieldAtom file s fields ty field v = .known b)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases shape : v <;> rw [shape] at known ev <;> try simp [resultFieldAtom] at known
  case parts inits pos =>
    split at known <;> try contradiction
    rename_i fieldType value selected
    cases ev with
    | parts eval =>
      obtain ⟨computed, lookup, evaluated⟩ := fieldInitializer_sound selected eval
      obtain ⟨x, rfl, lo, hi⟩ := estimateCallIn_sound hs hf _ known evaluated
      exact ⟨x, by simp [Result.project, lookup], lo, hi⟩
  case path head parts =>
    cases parts with
    | cons => simp [resultFieldAtom] at known
    | nil =>
      simp only [resultFieldAtom] at known
      split at known <;> try contradiction
      rename_i noTag
      split at known <;> try contradiction
      rename_i bound found
      cases known
      obtain ⟨record, x, bound', projected, lo, hi⟩ := hf _ _ _ found
      cases ev with
      | tagAlone tag => simp [tag] at noTag
      | value _ absent => rw [bound'] at absent; contradiction
      | param _ lookup path _ =>
        rw [bound'] at lookup
        cases lookup
        simp only [Result.project, Option.some.injEq] at path
        subst path
        exact ⟨x, projected [field] rfl, lo, hi⟩

mutual

/-- Estimate either a whole numeric result or one part of a record result.
Both use the same binding and branch traversal. -/
private def estimateReturnValue (file : File) (target : Option Name) (s : Scope)
    (fields : FieldScope) (guards : GuardScope) (ty : String) : Value → Estimate
  | .ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    hull
      (estimateReturnBody file target ty yes (refineTypedBranchFields file guards fields operandType op.op true left right)
        guards (refineBranch file s operandType op.op true left right) (yesSteps.getD []))
      (estimateReturnBody file target ty no (refineTypedBranchFields file guards fields operandType op.op false left right)
        guards (refineBranch file s operandType op.op false left right) (noSteps.getD []))
  | value =>
    match target with
    | none => estimateCallIn file s fields ty value
    | some field => resultFieldAtom file s fields ty field value
termination_by value => sizeOf value
decreasing_by
  all_goals
    simp_wf
    first | have smaller := defaultStepsSize yesSteps; omega
          | have smaller := defaultStepsSize noSteps; omega

private def estimateReturnBody (file : File) (target : Option Name) (ty : String) (ret : Value)
    (fields : FieldScope) (guards : GuardScope) : Scope → List Step → Estimate
  | s, [] => estimateReturnValue file target s fields guards ty ret
  | s, .bind n t v :: rest =>
    match estimateReturnValue file none s fields guards t.text v with
    | .known b =>
      estimateReturnBody file target ty ret (fields.forget n.text) ((n.text, t.text) :: guards)
        ((n.text, some b) :: s) rest
    | .overflow op rep => .overflow op rep
    | .unknown =>
      if (file.partTypes t.text).isEmpty then .unknown
      else estimateReturnBody file target ty ret (fields.forget n.text) ((n.text, t.text) :: guards)
        ((n.text, none) :: s) rest
  | _, _ => .unknown
termination_by _ steps => sizeOf ret + sizeOf steps

end

private def ReturnBounds (target : Option Name) (b : Bounds) (r : Result) : Prop :=
  b.contains (r.project target.toList |>.getD (.text ""))

private theorem ReturnBounds.field {field : Name} {r : Result} {b : Bounds}
    (known : ReturnBounds (some field) b r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  obtain ⟨x, number, lo, hi⟩ := known
  change (r.project [field]).getD (.text "") = .number x at number
  cases projected : r.project [field] with
  | none => simp [projected] at number
  | some value =>
    simp only [projected, Option.getD_some] at number
    exact ⟨x, congrArg some number, lo, hi⟩

private theorem ReturnBounds.whole {r : Result} {b : Bounds}
    (known : ReturnBounds none b r) : b.contains r := by
  cases r <;> simpa [ReturnBounds, Result.project] using known

private theorem ReturnBounds.ofWhole {r : Result} {b : Bounds}
    (known : b.contains r) : ReturnBounds none b r := by
  cases r <;> simpa [ReturnBounds, Result.project] using known

private theorem ReturnBounds.ofField {field : Name} {r : Result} {b : Bounds}
    (known : ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi) :
    ReturnBounds (some field) b r := by
  obtain ⟨x, projected, lo, hi⟩ := known
  exact ⟨x, by simp [projected], lo, hi⟩

mutual

private theorem estimateReturnValue_sound {file : File} {target : Option Name} {s : Scope}
    {fields : FieldScope} {guards : GuardScope} {env : Env} {ty : String}
    {value : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (hs : Models s env) (hf : FieldModels fields env) (hg : GuardModels guards env)
    (known : estimateReturnValue file target s fields guards ty value = .known b)
    (ev : SourceEvaluates file withMatch env value ty r) : ReturnBounds target b r := by
  cases shape : value <;> rw [shape] at known ev <;> try simp only [estimateReturnValue] at known
  all_goals try
    cases target with
    | none => exact ReturnBounds.ofWhole (estimateCallIn_sound hs hf _ (by simpa [estimateReturnValue] using known) ev)
    | some field => exact ReturnBounds.ofField (resultFieldAtom_sound hs hf (by simpa [estimateReturnValue] using known) ev)
  case ifValue op left right operandType yes no pos =>
    obtain ⟨yesSteps, yesValue⟩ := yes
    obtain ⟨noSteps, noValue⟩ := no
    cases ev with
    | ifValue _ first second body =>
      simp only [estimateReturnValue] at known
      dsimp only at body
      let yesScope := refineBranch file s operandType op.op true left right
      let noScope := refineBranch file s operandType op.op false left right
      let yesFields := refineTypedBranchFields file guards fields operandType op.op true left right
      let noFields := refineTypedBranchFields file guards fields operandType op.op false left right
      change hull (estimateReturnBody file target ty yesValue yesFields guards yesScope (yesSteps.getD []))
        (estimateReturnBody file target ty noValue noFields guards noScope (noSteps.getD [])) = .known b at known
      cases yesBound : estimateReturnBody file target ty yesValue yesFields guards yesScope (yesSteps.getD []) <;>
        cases noBound : estimateReturnBody file target ty noValue noFields guards noScope (noSteps.getD []) <;>
        rw [yesBound, noBound] at known <;> try contradiction
      split at body
      · rename_i taken
        exact hull_contains known (.inl ⟨_, rfl, estimateReturnBody_sound
          (refineBranch_sound hs first second taken) (refineTypedBranchFields_sound hf hg first second taken)
          hg yesBound body⟩)
      · rename_i skipped
        exact hull_contains known (.inr ⟨_, rfl, estimateReturnBody_sound
          (refineBranch_sound hs first second (by simpa using skipped))
          (refineTypedBranchFields_sound hf hg first second (by simpa using skipped)) hg noBound body⟩)
termination_by sizeOf value
decreasing_by
  all_goals
    simp_wf
    rw [shape]
    simp_wf
    have yesSize := defaultStepsSize yesSteps
    have noSize := defaultStepsSize noSteps
    omega

private theorem estimateReturnBody_sound {file : File} {target : Option Name} {ty : String}
    {ret : Value} {withMatch : Bool} {b : Bounds} {r : Result} :
    ∀ {fields : FieldScope} {guards : GuardScope} {s : Scope} {env : Env} {steps : List Step},
      Models s env → FieldModels fields env → GuardModels guards env →
      estimateReturnBody file target ty ret fields guards s steps = .known b →
      SourceEvaluatesBody file withMatch env steps ret ty r → ReturnBounds target b r
  | _, _, _, _, [], hs, hf, hg, known, .ret ev =>
    estimateReturnValue_sound hs hf hg (by simpa [estimateReturnBody] using known) ev
  | _, _, _, _, .bind n t v :: _, hs, hf, hg, known, .bind value body => by
    simp only [estimateReturnBody] at known
    split at known
    · rename_i bound estimated
      exact estimateReturnBody_sound
        (hs.bind _ (by intro k hk; cases hk; exact (estimateReturnValue_sound hs hf hg estimated value).whole))
        (hf.bind _ _) (hg.bind _ _ _) known body
    · contradiction
    · split at known <;> try contradiction
      exact estimateReturnBody_sound (hs.bind _ (by intro b' h; contradiction))
        (hf.bind _ _) (hg.bind _ _ _) known body
  | _, _, _, _, .call .. :: _, _, _, _, known, _ => by simp [estimateReturnBody] at known
  | _, _, _, _, .ask .. :: _, _, _, _, known, _ => by simp [estimateReturnBody] at known
termination_by _ _ _ _ steps _ _ _ _ _ => sizeOf ret + sizeOf steps

end

def resultField (file : File) (s : Scope) (fields : FieldScope) (ty : String) (field : Name)
    (v : Value) (guards : GuardScope := []) : Estimate :=
  estimateReturnValue file (some field) s fields guards ty v

theorem resultFieldWithGuards_sound {file : File} {s : Scope} {fields : FieldScope} {env : Env}
    {ty : String} {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool} {guards : GuardScope}
    (hs : Models s env) (hf : FieldModels fields env) (known : resultField file s fields ty field v guards = .known b)
    (ev : SourceEvaluates file withMatch env v ty r) (hg : GuardModels guards env) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi :=
  (estimateReturnValue_sound hs hf hg known ev).field

theorem resultField_sound {file : File} {s : Scope} {fields : FieldScope} {env : Env} {ty : String}
    {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (hs : Models s env) (hf : FieldModels fields env) (known : resultField file s fields ty field v = .known b)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi :=
  resultFieldWithGuards_sound hs hf known ev (emptyGuardModels env)

def resultFieldBody (file : File) (ty : String) (field : Name) (ret : Value)
    (fields : FieldScope) (s : Scope) (steps : List Step) (guards : GuardScope := []) : Estimate :=
  estimateReturnBody file (some field) ty ret fields guards s steps

theorem resultFieldBodyWithGuards_sound {file : File} {ty : String} {field : Name} {ret : Value}
    {withMatch : Bool} {b : Bounds} {r : Result} {fields : FieldScope} {s : Scope}
    {env : Env} {steps : List Step} {guards : GuardScope}
    (hs : Models s env) (hf : FieldModels fields env)
    (known : resultFieldBody file ty field ret fields s steps guards = .known b)
    (ev : SourceEvaluatesBody file withMatch env steps ret ty r)
    (hg : GuardModels guards env) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi :=
  (estimateReturnBody_sound hs hf hg known ev).field

theorem resultFieldBody_sound {file : File} {ty : String} {field : Name} {ret : Value}
    {withMatch : Bool} {b : Bounds} {r : Result} {fields : FieldScope} {s : Scope}
    {env : Env} {steps : List Step}
    (hs : Models s env) (hf : FieldModels fields env)
    (known : resultFieldBody file ty field ret fields s steps = .known b)
    (ev : SourceEvaluatesBody file withMatch env steps ret ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi :=
  resultFieldBodyWithGuards_sound hs hf known ev (emptyGuardModels env)

private theorem admittedParameterGuards {file : File} {f : FnDecl} :
    ∀ {params args}, ArgsAdmitted file f params args →
      GuardModels (parameterGuards params) (bindParams params args)
  | [], [], _ => emptyGuardModels []
  | _ :: _, _ :: _, admitted => (admittedParameterGuards admitted.2).bind _ _ _

/-- A numeric return with a field guard can use typed local bindings as well as
the requirements already available on its parameters. -/
def estimateRangeReturn (file : File) (f : FnDecl) : Estimate :=
  if bodyHasLongFieldGuard file f then
    estimateReturnBody file none f.result.text f.returnValue (paramFields file f)
      (parameterGuards f.params) (contractScope file f) f.steps
  else
    estimateCallBodyIn file f.result.text f.returnValue (paramFields file f) (contractScope file f) f.steps

theorem estimateRangeReturn_sound {file : File} {f : FnDecl} {args : List Result}
    {withMatch : Bool} {r : Result} {b : Bounds}
    (admitted : ArgsAdmitted file f f.params args)
    (fields : FieldArgsAdmitted file f (bindParams f.params args))
    (known : estimateRangeReturn file f = .known b)
    (ev : SourceEvaluatesBody file withMatch (bindParams f.params args)
      f.steps f.returnValue f.result.text r) : b.contains r := by
  unfold estimateRangeReturn at known
  split at known
  · exact (estimateReturnBody_sound (contractScope_sound admitted) (paramFields_sound fields)
      (admittedParameterGuards admitted) known ev).whole
  · exact estimateCallBodyIn_sound (contractScope_sound admitted) (paramFields_sound fields) known ev

/-- Start a guarded long field estimate from the typed parameters and locals. -/
def estimateGuardedLongField (file : File) (f : FnDecl) : Estimate :=
  if bodyHasLongFieldGuard file f then
    estimateReturnBody file none f.result.text f.returnValue (longParameterFields file f.params) (parameterGuards f.params)
      (unknownParamScope f.params) f.steps
  else .unknown

theorem estimateGuardedLongField_sound {file : File} {f : FnDecl} {args : List Result}
    {withMatch : Bool} {r : Result} {b : Bounds}
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (known : estimateGuardedLongField file f = .known b)
    (ev : SourceEvaluatesBody file withMatch (bindParams f.params args)
      f.steps f.returnValue f.result.text r) : b.contains r := by
  unfold estimateGuardedLongField at known
  split at known <;> try contradiction
  exact (estimateReturnBody_sound (unknownParamScope_sound shapes) (longParameterFields_sound listOK shapes)
    (parameterGuards_sound shapes) known ev).whole

/-- A literal comparison with the returned input can give a one-sided bound. -/
private def conditionalEndpoint (upper : Bool) (b : Bounds) (threshold : Int) : Evidence :=
  if upper then { lo := none, hi := some (max b.hi threshold) }
  else { lo := some (min b.lo (threshold + 1)), hi := none }

private def branchFieldEvidence (file : File) (f : FnDecl) (field : Name) (upper : Bool) : Option Evidence := do
  let [param] := f.params | none
  let some (.ifValue cmp (.path root [part]) (.number digits _) operandType yes no _) :=
    returnedInitializer file f.result.text f.steps f.returnValue | none
  let original := if upper then yes else no
  let replacement := if upper then no else yes
  if (cmp.op == .lessEqual || cmp.op == .less) && root.text == param.name.text && part.text == field.text &&
      followParts file param.type.text [part] == some operandType && intBacked file operandType &&
      param.type.text == f.result.text &&
      returnsInput file { f with steps := original.steps.getD [], returnValue := original.result } field root part then do
    let .known b := resultFieldBody file f.result.text field replacement.result
      (paramFields file f) (contractScope file f) (replacement.steps.getD []) | none
    some (conditionalEndpoint upper b (if cmp.op = .less then digits.toInt! - 1 else digits.toInt!))
  else none

def conditionalFieldEvidence (file : File) (f : FnDecl) (field : Name) : Option Evidence :=
  (branchFieldEvidence file f field false).orElse fun _ => branchFieldEvidence file f field true

theorem integerShape {file : File} {ty : String} {r : Result}
    (numeric : intBacked file ty = true) (shape : HasShape file r ty) : ∃ x, r = .number x := by
  unfold intBacked at numeric
  split at numeric <;> try contradiction
  rename_i decl rep found stored
  cases shape <;> simp_all [File.rangeItem?]

/-- The shape of the whole record or a directly observed numeric field suffices
to use a checked field bound. -/
def FieldResultKnown (file : File) (r : Result) (ty : String) (field : Name) : Prop :=
  HasShape file r ty ∨ ∃ x, r.project [field] = some (.number x)

private theorem branchFieldEvidence_sound {file : File} {f : FnDecl} {field : Name}
    {upper : Bool} {e : Evidence} {args : List Result} {r : Result} {withMatch : Bool}
    (known : branchFieldEvidence file f field upper = some e)
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params ∨ FieldResultKnown file r f.result.text field)
    (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args))
    (ev : SourceEvaluatesBody file withMatch (bindParams f.params args)
      f.steps f.returnValue f.result.text r) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  unfold branchFieldEvidence at known
  dsimp only at known
  split at known <;> try contradiction
  rename_i p params
  split at known <;> try contradiction
  rename_i cmp root part digits numberPos operandType yes no ifPos origin
  by_cases accepted :
      ((cmp.op == .lessEqual || cmp.op == .less) && root.text == p.name.text && part.text == field.text &&
        followParts file p.type.text [part] == some operandType && intBacked file operandType &&
        p.type.text == f.result.text &&
        returnsInput file { f with steps := (if upper then yes else no).steps.getD [], returnValue := (if upper then yes else no).result } field root part) = true
  case neg => simp only [if_neg accepted, reduceCtorEq] at known
  simp only [if_pos accepted] at known
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at accepted
  obtain ⟨⟨⟨⟨⟨⟨comparison, rootName⟩, partName⟩, fieldType⟩, numeric⟩, typeName⟩, preserved⟩ := accepted
  cases estimated : resultFieldBody file f.result.text field (if upper then no else yes).result
      (paramFields file f) (contractScope file f) ((if upper then no else yes).steps.getD [])
  case unknown => simp [estimated] at known
  case overflow => simp [estimated] at known
  rename_i b
  simp [estimated] at known
  subst e
  have evaluated := returnedInitializer_sound origin ev
  cases evaluated with
  | @ifValue _ _ _ _ _ _ leftResult rightResult _ _ _ _ _ left right branch =>
    dsimp only at branch
    have inputBranch
        (taken : cmp.op.test leftResult rightResult = upper)
        (evaluatedInput : SourceEvaluatesBody file withMatch (bindParams f.params args)
          ((if upper then yes else no).steps.getD []) (if upper then yes else no).result f.result.text r) :
        ∃ x, r.project [field] = some (.number x) ∧ (conditionalEndpoint upper b (if cmp.op = .less then digits.toInt! - 1 else digits.toInt!)).contains x := by
      have branch := evaluatedInput
      have test := taken
      cases args with
      | nil => simp [params, ArgsAdmitted] at hargs
      | cons original tail =>
        cases tail with
        | cons other rest => simp [params, ArgsAdmitted] at hargs
        | nil =>
          have bound : (bindParams f.params [original]).lookup root.text = some original := by
            simp [params, rootName, bindParams]
          obtain ⟨returned, sameField⟩ := returnsInput_value preserved branch bound
          have numericProjection : ∃ x, original.project [part] = some (.number x) := by
            rcases shapes with inputShape | outputShape | outputNumber
            · rw [params] at inputShape
              cases inputShape with
              | cons first _ =>
                obtain ⟨operand, projected, operandShape⟩ :=
                  project_shape file listOK [part] original p.type.text operandType first fieldType
                obtain ⟨x, rfl⟩ := integerShape numeric operandShape
                exact ⟨x, projected⟩
            · have originalShape : HasShape file original p.type.text := by
                simpa [typeName, returned] using outputShape
              obtain ⟨operand, projected, operandShape⟩ :=
                project_shape file listOK [part] original p.type.text operandType originalShape fieldType
              obtain ⟨x, rfl⟩ := integerShape numeric operandShape
              exact ⟨x, projected⟩
            · obtain ⟨x, projected⟩ := outputNumber
              rw [returned] at projected
              exact ⟨x, by cases original <;> simpa [Result.project, sameField] using projected⟩
          obtain ⟨x, projected⟩ := numericProjection
          have actual := matchesField_sound (field := part) (by simp [matchesPath]) left bound projected
          cases actual
          cases right
          have output : r.project [field] = some (.number x) := by
            rw [returned]
            cases original <;> simpa [Result.project, sameField] using projected
          cases upper
          · have bigger : (if cmp.op = .less then digits.toInt! - 1 else digits.toInt!) < x := by
              rcases comparison with cmpEq | cmpEq <;> simp [cmpEq, Op.test] at test ⊢ <;> omega
            exact ⟨x, output, by simp [conditionalEndpoint, Evidence.contains]; omega⟩
          · have smaller : x ≤ (if cmp.op = .less then digits.toInt! - 1 else digits.toInt!) := by
              rcases comparison with cmpEq | cmpEq <;> simp [cmpEq, Op.test] at test ⊢ <;> omega
            exact ⟨x, output, by simp [conditionalEndpoint, Evidence.contains]; omega⟩
    have replacementBranch
        (evaluatedReplacement : SourceEvaluatesBody file withMatch (bindParams f.params args)
          ((if upper then no else yes).steps.getD []) (if upper then no else yes).result f.result.text r) :
        ∃ x, r.project [field] = some (.number x) ∧ (conditionalEndpoint upper b (if cmp.op = .less then digits.toInt! - 1 else digits.toInt!)).contains x := by
      obtain ⟨x, projected, lo, hi⟩ :=
        resultFieldBody_sound (contractScope_sound hargs) (paramFields_sound hfields) estimated evaluatedReplacement
      exact ⟨x, projected, by cases upper <;> simp [conditionalEndpoint, Evidence.contains] <;> omega⟩
    split at branch
    · rename_i taken
      by_cases upperBound : upper = true
      · exact inputBranch (taken.trans upperBound.symm) (by simpa [upperBound] using branch)
      · exact replacementBranch (by simpa [upperBound] using branch)
    · rename_i skipped
      by_cases upperBound : upper = true
      · exact replacementBranch (by simpa [upperBound] using branch)
      · have same : cmp.op.test leftResult rightResult = upper := by
          have eqFalse (value : Bool) (notTrue : value ≠ true) : value = false := by
            cases value <;> simp_all
          exact (eqFalse _ skipped).trans (eqFalse _ upperBound).symm
        exact inputBranch same (by simpa [upperBound] using branch)

theorem conditionalFieldEvidence_sound {file : File} {f : FnDecl} {field : Name}
    {e : Evidence} {args : List Result} {r : Result} {withMatch : Bool}
    (known : conditionalFieldEvidence file f field = some e)
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params ∨ FieldResultKnown file r f.result.text field)
    (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args))
    (ev : SourceEvaluatesBody file withMatch (bindParams f.params args)
      f.steps f.returnValue f.result.text r) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  cases lower : branchFieldEvidence file f field false with
  | none =>
    exact branchFieldEvidence_sound (by simpa [conditionalFieldEvidence, lower] using known)
      listOK shapes hargs hfields ev
  | some bound =>
    simp [conditionalFieldEvidence, lower] at known
    subst bound
    exact branchFieldEvidence_sound lower listOK shapes hargs hfields ev

def fieldLiteralHolds (comparison : Comparison) (expected actual : Result) : Bool :=
  match comparison with
  | .eq => decide (actual = expected)
  | .ne => decide (actual ≠ expected)
  | _ => false

mutual
/-- The contents of a literal, with all payloads intact. -/
def contractLiteralResult (file : File) (ty : String) : Value → Option Result
  | .number digits _ => some (.number digits.toInt!)
  | .decimal text _ => some (.decimal (decimalBits text))
  | .text text _ => some (.text text)
  | .path name [] =>
    if (choiceOf? file ty name.text).isSome then some (.tag name.text []) else none
  | .tag name fields => (contractLiteralFields file (file.choicePartTypes ty name.text) fields).map (.tag name.text)
  | .parts fields _ => (contractLiteralFields file (file.partTypes ty) fields).map .parts
  | .list values _ => (contractLiteralResults file ((file.listItem? ty).getD "") values).map .list
  | _ => none
termination_by v => sizeOf v

def contractLiteralFields (file : File) : List String → List (Name × Value) → Option (List (String × Result))
  | _, [] => some []
  | ty :: types, (name, value) :: rest => do
    let r ← contractLiteralResult file ty value
    let rs ← contractLiteralFields file types rest
    pure ((name.text, r) :: rs)
  | [], _ :: _ => none
termination_by _ fields => sizeOf fields

def contractLiteralResults (file : File) (ty : String) : List Value → Option (List Result)
  | [] => some []
  | value :: rest => do
    let r ← contractLiteralResult file ty value
    let rs ← contractLiteralResults file ty rest
    pure (r :: rs)
termination_by values => sizeOf values
end

mutual
theorem contractLiteralResult_sound {file : File} {env : Env} {ty : String} {withMatch : Bool}
    (v : Value) {expected actual : Result}
    (known : contractLiteralResult file ty v = some expected)
    (ev : SourceEvaluates file withMatch env v ty actual) : actual = expected := by
  cases v <;> try simp only [contractLiteralResult, reduceCtorEq] at known
  case number => cases ev; exact Option.some.inj known
  case decimal => cases ev; exact Option.some.inj known
  case text => cases ev; exact Option.some.inj known
  case path name parts =>
    cases parts with
    | cons => simp [contractLiteralResult] at known
    | nil =>
      simp only [contractLiteralResult] at known
      split at known <;> try contradiction
      rename_i tag
      cases known
      cases ev with
      | tagAlone => rfl
      | param noTag _ _ _ => simp [noTag rfl] at tag
      | value noTag _ _ _ _ => simp [noTag rfl] at tag
  case tag name fields =>
    cases ev with
    | tag evaluated =>
      simp only [contractLiteralResult, Option.map_eq_some_iff] at known
      obtain ⟨parts, found, rfl⟩ := known
      rw [contractLiteralFields_sound fields found evaluated]
  case parts fields pos =>
    cases ev with
    | parts evaluated =>
      simp only [contractLiteralResult, Option.map_eq_some_iff] at known
      obtain ⟨parts, found, rfl⟩ := known
      rw [contractLiteralFields_sound fields found evaluated]
  case list values pos =>
    cases ev with
    | list evaluated =>
      simp only [contractLiteralResult, Option.map_eq_some_iff] at known
      obtain ⟨items, found, rfl⟩ := known
      rw [contractLiteralResults_sound values found evaluated]
termination_by sizeOf v

theorem contractLiteralFields_sound {file : File} {env : Env} {types : List String} {withMatch : Bool}
    (fields : List (Name × Value)) {expected actual : List (String × Result)}
    (known : contractLiteralFields file types fields = some expected)
    (ev : SourceEvaluatesFields file withMatch env fields types actual) : actual = expected := by
  cases ev with
  | nil => simpa [contractLiteralFields] using known
  | cons evaluated rest =>
    simp only [contractLiteralFields, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at known
    obtain ⟨first, firstKnown, other, otherKnown, rfl⟩ := known
    rw [contractLiteralResult_sound _ firstKnown evaluated, contractLiteralFields_sound _ otherKnown rest]
termination_by sizeOf fields

theorem contractLiteralResults_sound {file : File} {env : Env} {ty : String} {withMatch : Bool}
    (values : List Value) {expected actual : List Result}
    (known : contractLiteralResults file ty values = some expected)
    (ev : SourceEvaluatesItems file withMatch env values ty actual) : actual = expected := by
  cases ev with
  | nil => simpa [contractLiteralResults] using known
  | cons evaluated rest =>
    simp only [contractLiteralResults, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at known
    obtain ⟨first, firstKnown, other, otherKnown, rfl⟩ := known
    rw [contractLiteralResult_sound _ firstKnown evaluated, contractLiteralResults_sound _ otherKnown rest]
termination_by sizeOf values
end

theorem projectAppend {r a : Result} {parts : List Name} (tail : List Name)
    (h : r.project parts = some a) : r.project (parts ++ tail) = a.project tail := by
  induction parts generalizing r with
  | nil => simp [Result.project] at h; subst r; rfl
  | cons p ps ih =>
    cases r <;> simp only [List.cons_append, Result.project] at h ⊢ <;> try contradiction
    all_goals
      repeat' split at h <;> simp_all only [↓reduceIte] <;> try contradiction
      all_goals first | rfl | apply ih; assumption

abbrev LiteralFields := String → List Name → Option Result

def LiteralFieldsModel (known : LiteralFields) (env : Env) : Prop :=
  ∀ root parts value, known root parts = some value →
    ∃ record, env.lookup root = some record ∧ record.project parts = some value

/-- The nonnumeric value at a path through a literal or through a known local. -/
def literalRecordValue (file : File) (locals : LiteralFields) : List Name → String → Value → Option Result
  | parts, ty, .path root leading =>
    if leading.isEmpty && (choiceOf? file ty root.text).isSome then
      if parts.isEmpty then some (.tag root.text []) else none
    else locals root.text (leading ++ parts)
  | [], ty, value => contractLiteralResult file ty value
  | part :: rest, ty, .parts fields _ => do
    let (type, value) ← fieldInitializer part.text fields (file.partTypes ty)
    literalRecordValue file locals rest type value
  | _, _, _ => none

private theorem literalPathValue_sound {file : File} {locals : LiteralFields} {env : Env}
    {withMatch : Bool} {root : Name} {leading parts : List Name} {ty : String} {actual r : Result}
    (model : LiteralFieldsModel locals env)
    (known : literalRecordValue file locals parts ty (.path root leading) = some actual)
    (ev : SourceEvaluates file withMatch env (.path root leading) ty r) :
    r.project parts = some actual := by
  simp only [literalRecordValue] at known
  split at known
  · rename_i tagFound
    simp only [Bool.and_eq_true, List.isEmpty_iff] at tagFound
    obtain ⟨rfl, tagFound⟩ := tagFound
    split at known <;> try contradiction
    rename_i noParts
    have nil : parts = [] := List.isEmpty_iff.mp noParts
    subst parts
    cases known
    cases ev with
    | tagAlone => rfl
    | param noTag _ _ _ => simp [noTag rfl] at tagFound
    | value noTag _ _ _ _ => simp [noTag rfl] at tagFound
  · rename_i localOnly
    obtain ⟨record, lookup, found⟩ := model root.text _ _ known
    cases ev with
    | tagAlone tag => simp [tag] at localOnly
    | value _ absent _ _ _ => rw [absent] at lookup; contradiction
    | param _ bound projection _ =>
      rw [lookup] at bound
      cases bound
      rwa [projectAppend parts projection] at found

theorem literalRecordValue_sound {file : File} {locals : LiteralFields} {env : Env} {withMatch : Bool}
    (model : LiteralFieldsModel locals env) :
    ∀ {parts ty v actual r}, literalRecordValue file locals parts ty v = some actual →
      SourceEvaluates file withMatch env v ty r → r.project parts = some actual
  | [], _, v, _, _, known, ev => by
    cases v <;> try exact congrArg some (contractLiteralResult_sound _ known ev)
    case path => exact literalPathValue_sound model known ev
  | part :: rest, _, v, _, _, known, ev => by
    cases v <;> try contradiction
    case path => exact literalPathValue_sound model known ev
    case parts fields _ =>
      simp only [literalRecordValue, Option.bind_eq_bind, Option.bind_eq_some_iff] at known
      obtain ⟨⟨fieldType, value⟩, found, candidate⟩ := known
      cases ev with
      | parts evaluated =>
        obtain ⟨r, lookup, evaluation⟩ := fieldInitializer_sound found evaluated
        have projected := literalRecordValue_sound model candidate evaluation
        simpa [Result.project, lookup] using projected

end Buttermilk.Verification
