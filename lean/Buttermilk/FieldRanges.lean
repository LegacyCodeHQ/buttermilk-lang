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
def fieldPre (f : FnDecl) (root field : String) : List Predicate :=
  f.pre.filter fun c => c.subject.text == root && c.field.map (·.text) == some field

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
      (∀ part : Name, part.text = field → record.project [part] = some (.number x)) ∧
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

/-- The range of one field of a returned record: a record literal's initializer, or
a record whose field range is known. -/
def resultField (file : File) (s : Scope) (fields : FieldScope) (ty : String) (field : Name) : Value → Estimate
  | .parts inits _ =>
    match fieldInitializer field.text inits (file.partTypes ty) with
    | some (fieldType, value) => estimateCallIn file s fields fieldType value
    | none => .unknown
  | .path n [] =>
    if (choiceOf? file ty n.text).isNone then
      match fields n.text field.text with
      | some b => .known b
      | none => .unknown
    else .unknown
  | _ => .unknown

theorem resultField_sound {file : File} {s : Scope} {fields : FieldScope} {env : Env} {ty : String}
    {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (hs : Models s env) (hf : FieldModels fields env) (known : resultField file s fields ty field v = .known b)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v <;> try simp [resultField] at known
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
    | cons => simp [resultField] at known
    | nil =>
      simp only [resultField] at known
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
        exact ⟨x, projected field rfl, lo, hi⟩

/-- A field of the result through the body's integer bindings. -/
def resultFieldBody (file : File) (ty : String) (field : Name) (ret : Value) :
    FieldScope → Scope → List Step → Estimate
  | fields, s, [] => resultField file s fields ty field ret
  | fields, s, .bind n t v :: rest =>
    match estimateCallIn file s fields t.text v with
    | .known b => resultFieldBody file ty field ret (fields.forget n.text) ((n.text, some b) :: s) rest
    | _ => .unknown
  | _, _, _ => .unknown

theorem resultFieldBody_sound {file : File} {ty : String} {field : Name} {ret : Value} {withMatch : Bool}
    {b : Bounds} {r : Result} :
    ∀ {fields : FieldScope} {s : Scope} {env : Env} {steps : List Step},
      Models s env → FieldModels fields env → resultFieldBody file ty field ret fields s steps = .known b →
      SourceEvaluatesBody file withMatch env steps ret ty r →
      ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi
  | _, _, _, [], hs, hf, known, .ret ev => resultField_sound hs hf (by simpa [resultFieldBody] using known) ev
  | _, _, _, .bind n t v :: rest, hs, hf, known, .bind value body => by
    simp only [resultFieldBody] at known
    split at known <;> try contradiction
    rename_i bound estimated
    exact resultFieldBody_sound
      (hs.bind _ (by intro k hk; cases hk; exact estimateCallIn_sound hs hf _ estimated value))
      (hf.bind _ _) known body
  | _, _, _, .call .. :: _, _, _, known, _ => by simp [resultFieldBody] at known
  | _, _, _, .ask .. :: _, _, _, known, _ => by simp [resultFieldBody] at known

/-- Check a guarantee of a function with field ranges against every admitted input. -/
def rangeOutcome (file : File) (f : FnDecl) (c : Predicate) : Outcome :=
  let bad := fun (why : String) => Outcome.failed {
    id := ErrorId.K5, position := c.subject.position, found := Found.text c.subject.text
    message := s!"cannot prove `{describe c}` for `{f.name.text}`: {why}"
    fix := "check the return expression and the permitted inputs" }
  let estimate := match c.field with
    | some field => resultFieldBody file f.result.text field f.returnValue (paramFields file f) (contractScope file f) f.steps
    | none => estimateCallBodyIn file f.result.text f.returnValue (paramFields file f) (contractScope file f) f.steps
  match estimate with
  | .unknown => bad "the return expression has no proven bound"
  | .overflow op rep => .failed {
      id := .K6, position := op.position, found := .text op.op.symbol
      message := s!"`{op.op.symbol}` in `{f.name.text}` may exceed the range of `{rep}`"
      fix := "restrict the inputs or change the arithmetic" }
  | .known b =>
    if b.evidence.proves c then .proved b.evidence
    else bad s!"the known range is {b.lo} to {b.hi}"

def rangeCheck (file : File) (f : FnDecl) (c : Predicate) : Check :=
  ⟨.ensures, f.name.text, c, c.subject.position, rangeOutcome file f c⟩

/-- A checked guarantee on a field of the result holds for every result of the body,
given arguments that meet the function's requirements. -/
theorem rangeCheck_field_sound {withMatch : Bool} {file : File} {f : FnDecl} {c : Predicate} {field : Name}
    (ok : (rangeCheck file f c).error? = none) (hc : c.field = some field)
    {args : List Result} (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args)) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ x, r.project [field] = some (.number x) ∧ Holds c x := by
  change (rangeOutcome file f c).error? = none at ok
  unfold rangeOutcome at ok
  simp only [hc] at ok
  split at ok <;> try contradiction
  rename_i b known
  split at ok <;> try contradiction
  rename_i proves
  obtain ⟨x, projected, lo, hi⟩ :=
    resultFieldBody_sound (contractScope_sound hargs) (paramFields_sound hfields) known he
  exact ⟨x, projected, Evidence.proves_sound proves (Bounds.evidence_contains lo hi)⟩

/-- A checked guarantee on an integer result holds for every result of the body,
given arguments that meet the function's requirements. -/
theorem rangeCheck_result_sound {withMatch : Bool} {file : File} {f : FnDecl} {c : Predicate}
    (ok : (rangeCheck file f c).error? = none) (hc : c.field = none)
    {args : List Result} (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args)) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ x, r = .number x ∧ Holds c x := by
  change (rangeOutcome file f c).error? = none at ok
  unfold rangeOutcome at ok
  simp only [hc] at ok
  split at ok <;> try contradiction
  rename_i b known
  split at ok <;> try contradiction
  rename_i proves
  obtain ⟨x, rfl, lo, hi⟩ :=
    estimateCallBodyIn_sound (contractScope_sound hargs) (paramFields_sound hfields) known he
  exact ⟨x, rfl, Evidence.proves_sound proves (Bounds.evidence_contains lo hi)⟩

end Buttermilk.Verification
