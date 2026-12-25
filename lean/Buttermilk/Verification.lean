import Buttermilk.Precondition
import Buttermilk.Postcondition
import Buttermilk.DivisionCheck
import Buttermilk.Claims
import Buttermilk.Promises
import Buttermilk.ConversionCheck

/-! Compile-time verification after ordinary validity checking, before IR lowering. -/

namespace Buttermilk

namespace Verification

/-- Call obligations followed by return obligations. Call after ordinary validity
checking, which establishes the signatures and resolves names. -/
def checks (file : File) : List Check :=
  preChecks file ++ file.fns.flatMap (postChecks file)

/-- Only guarantees accepted by the expression-claim checker are available
as relational helper facts. -/
def checkedRelationClaim (file : File) : Relations.ClaimCheck :=
  fun f c => (checkedClaim file f c).error?.isNone

end Verification

/-- Verify contracts before lowering. Errors are the failed checks in order. -/
def verify (file : File) : List Error :=
  (Verification.checks file).filterMap Verification.Check.error? ++ Verification.divisionChecks file ++
    Verification.claimErrors file ++ Verification.platformPromiseErrors file ++ (Verification.conversionErrors file ++ Verification.Relations.errors file (Verification.checkedRelationClaim file))

namespace Verification

theorem verify_errors (file : File) :
    verify file = ((((preErrors file ++ file.fns.flatMap (postErrors file)) ++ divisionChecks file) ++
      claimErrors file) ++ platformPromiseErrors file) ++ (conversionErrors file ++ Relations.errors file (checkedRelationClaim file)) := by
  simp only [verify, checks, preErrors, List.filterMap_append, List.filterMap_flatMap, List.append_assoc]
  rfl

/-- Every relational call obligation in a verified program passes its check. -/
theorem verified_relation {file : File} (ok : verify file = []) {o : Relations.CallSite}
    (present : o ∈ Relations.sites file (checkedRelationClaim file)) : Relations.passes file o = true :=
  Relations.accepted
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).2).2 present

private theorem contractErrorsOfVerified {file : File} (ok : verify file = []) :
    preErrors file ++ file.fns.flatMap (postErrors file) = [] :=
  (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).1).1).1).1

private theorem acceptedClaim {file : File} (ok : verify file = []) {f : FnDecl}
    (mem : f ∈ file.fns) {c : Claim} (hc : c ∈ f.claims) :
    (checkedClaim file f c).error? = none := by
  have clean : claimErrors file = [] :=
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp
      (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).1).1).2
  have perClaim := List.flatMap_eq_nil_iff.mp clean f mem
  cases e : (checkedClaim file f c).error? with
  | none => rfl
  | some err =>
    have member : err ∈ f.claims.filterMap (fun c => (checkedClaim file f c).error?) :=
      List.mem_filterMap.mpr ⟨c, hc, e⟩
    rw [perClaim] at member
    cases member

/-- A verified entry point satisfies its effect guarantees for each completed
source execution selected by the input guard. Only a promised observation
depends on the platform honoring its promise. -/
theorem verified_effect {file : File} (valid : check file = []) (ok : verify file = []) {f : FnDecl}
    (named : file.fnNamed? f.name.text = some f) (entry : f.entry = true) {c : Claim} (hc : c ∈ f.claims)
    {facts goal} (parsed : Effects.contract file f c = some (facts, goal))
    {answers depth args calls r} (shapes : ShapeArgs file args f.params)
    (guarded : facts.holds (bindParams f.params args))
    (run : Source.RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    goal.holds file answers (bindParams f.params args) calls r := by
  have checked := acceptedClaim ok (List.mem_of_find?_eq_some named) hc
  have effect : usesEffectClaim file f c = true := by
    simp [usesEffectClaim, entry, parsed]
  simp only [checkedClaim, effect, ↓reduceIte] at checked
  exact Effects.outcome_sound checked parsed valid named shapes guarded run

/-- An accepted value guarantee holds for every pure evaluation on shaped
arguments that meet the requirements. -/
theorem verified_value_claim {file : File} (hv : Valid file) (ok : verify file = []) {f : FnDecl}
    (mem : f ∈ file.fns) {c : Claim} (hc : c ∈ f.claims)
    (valueClaim : usesEffectClaim file f c = false) {args : List Result}
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) {r : Result}
    (shape : HasShape file r f.result.text)
    (relationInputs : RelationalReturnInputs file f c args)
    (he : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    claimTrue file f (("result", r) :: bindParams f.params args) c = true := by
  have this := acceptedClaim ok mem hc
  simp only [checkedClaim, valueClaim, Bool.false_eq_true, ↓reduceIte] at this
  split at this
  · rename_i decision
    exact returnRelationProved_sound (valid_listOK file hv) (noStoredDefinedOps_of_valid hv) (Bool.and_eq_true_iff.mp decision).2
      shapes meets shape relationInputs he
  · exact claimOutcome_sound hv this shapes meets shape he

/-- A verified pure helper's guarantee holds on each permitted evaluation. -/
theorem verified_claim {file : File} (hv : Valid file) (ok : verify file = []) {f : FnDecl}
    (mem : f ∈ file.fns) (pureFn : f.entry = false) {c : Claim} (hc : c ∈ f.claims) {args : List Result}
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) {r : Result}
    (shape : HasShape file r f.result.text)
    (relationInputs : RelationalReturnInputs file f c args)
    (he : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    claimTrue file f (("result", r) :: bindParams f.params args) c = true :=
  verified_value_claim hv ok mem hc (by simp [usesEffectClaim, pureFn]) shapes meets shape relationInputs he

/-- Every accepted obligation holds in all environments its bindings describe. -/
theorem verified_calls {withMatch : Bool} {file : File} (ok : verify file = [])
    (o : Obligation) (mem : o ∈ obligations file) (ordinary : o.receiver = none) (plain : o.field = none)
    {env : Env} {r : Result}
    (here : KnownAt o.scope o.records env)
    (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x :=
  preconditions_sound file (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).1 o mem ordinary plain here he

/-- Every accepted call with a requirement on a field of its argument meets it
(notebook: reference/verification, "A field's range"). -/
theorem verified_field_calls {withMatch : Bool} {file : File} (ok : verify file = []) (valid : Valid file)
    (o : Obligation) (mem : o ∈ obligations file) (ordinary : o.receiver = none) {field : Name}
    (onField : o.field = some field) (numeric : o.pre.fieldLiteral = none) {env : Env} {r : Result}
    (here : KnownAt o.scope o.records env)
    (facts : RecordEvidenceModels file o.records env) (shape : HasShape file r o.type)
    (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r.project (field :: o.pre.fieldTail) = some (.number x) ∧ Holds o.pre x :=
  fieldArgumentCheck_sound file o
    (obligation_passed file (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).1 o mem)
    ordinary onField numeric here facts shape (valid_listOK file valid) he

/-- Every accepted text or choice field requirement holds for its argument. -/
theorem verified_literal_field_calls {withMatch : Bool} {file : File} (ok : verify file = [])
    (o : Obligation) (mem : o ∈ obligations file) (ordinary : o.receiver = none)
    {field : Name} {written : Value} (onField : o.field = some field)
    (literal : o.pre.fieldLiteral = some written) {env : Env} {r : Result}
    (model : LiteralFieldsModel o.records.literals env)
    (ev : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ expected actual,
      ((followParts file o.type (field :: o.pre.fieldTail)).bind fun ty => contractLiteralResult file ty written) =
        some expected ∧
      r.project (field :: o.pre.fieldTail) = some actual ∧
      fieldLiteralHolds o.pre.comparison expected actual = true :=
  literalFieldArgumentCheck_sound
    (obligation_passed file (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).1 o mem)
    ordinary onField literal model ev

private theorem rangeCheckPassed {file : File} (ok : verify file = []) {f : FnDecl} (mem : f ∈ file.fns)
    (ranges : usesFieldRanges file f = true) {c : Predicate} (hc : c ∈ f.post) (plain : c.fields = none) :
    (rangeCheck file f c).error? = none := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).2 f mem
  have perClause := List.flatMap_eq_nil_iff.mp
    (by simpa only [postErrors, postChecks, checkGuarantee, List.filterMap_flatMap] using checked) c hc
  cases result : (rangeCheck file f c).error? <;> simp_all

/-- A verified guarantee on a field of the result holds for every result, given
arguments that meet the function's requirements, on its parameters and their fields. -/
theorem verified_range_field_return {withMatch : Bool} {file : File} (ok : verify file = []) (valid : Valid file)
    {f : FnDecl} (mem : f ∈ file.fns) (ranges : usesFieldRanges file f = true)
    {c : Predicate} (hc : c ∈ f.post) (plain : c.fields = none) {field : Name} (onField : c.field = some field)
    {args : List Result} (shapes : ShapeArgs file args f.params) (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args)) {r : Result}
    (shape : HasShape file r f.result.text)
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ x, r.project [field] = some (.number x) ∧ Holds c x :=
  rangeCheck_field_sound (rangeCheckPassed ok mem ranges hc plain) onField (valid_listOK file valid) shapes hargs hfields shape he

/-- A verified guarantee on the integer result of a function with field ranges holds
for every result, given arguments that meet its requirements. -/
theorem verified_range_return {withMatch : Bool} {file : File} (ok : verify file = [])
    {f : FnDecl} (mem : f ∈ file.fns) (ranges : usesFieldRanges file f = true)
    {c : Predicate} (hc : c ∈ f.post) (plain : c.fields = none) (onResult : c.field = none)
    {args : List Result} (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args)) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ x, r = .number x ∧ Holds c x :=
  rangeCheck_result_sound (rangeCheckPassed ok mem ranges hc plain) onResult hargs hfields he

/-- Every accepted call with a field-sum requirement meets it before machine arithmetic. -/
theorem verified_sum_calls {withMatch : Bool} {file : File} (ok : verify file = [])
    (o : Obligation) (mem : o ∈ obligations file)
    {receiver : Value} {ty : String} {field : Name} (sum : o.receiver = some (receiver, ty, field))
    {env : Env} {record argument : Result} (hs : Models o.scope env)
    (records : RecordModels o.records env) (assumptions : SumModels o.assumptions env)
    (left : SourceEvaluates file withMatch env receiver ty record)
    (right : SourceEvaluates file withMatch env o.arg o.type argument) :
    ∃ x y, record.project [field] = some (.number x) ∧ argument = .number y ∧ Holds o.pre (x + y) :=
  sumArgumentCheck_sound file o
    (obligation_passed file (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).1 o mem)
    sum hs records assumptions left right

/-- A checked guarantee holds for every source result, including one computed
by a pure match. -/
theorem verified_return_result {withMatch : Bool} {file : File} (ok : verify file = [])
    {f : FnDecl} (mem : f ∈ file.fns) (noRanges : usesFieldRanges file f = false) {p : ParamDecl} (params : f.params = [p])
    {post : Predicate} (hc : post ∈ f.post) (numeric : post.fields = none) {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    (inRange : InTypeRange file p.type.text x) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text r) : ∃ y, r = .number y ∧ HoldsFor post x y := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).2 f mem
  have perClause := List.flatMap_eq_nil_iff.mp
    (by simpa only [postErrors, postChecks, checkGuarantee, noRanges, Bool.false_eq_true, ↓reduceIte, List.filterMap_flatMap] using checked) post hc
  simp [params, numeric] at perClause
  exact postCheck_sound perClause params hx inRange he

/-- A checked guarantee of a function whose parameters are not one holds for
every result, given arguments that meet each parameter's requirements. -/
theorem verified_return_many {withMatch : Bool} {file : File} (ok : verify file = [])
    {f : FnDecl} (mem : f ∈ file.fns) (noRanges : usesFieldRanges file f = false) (notOne : ∀ p, f.params ≠ [p])
    {post : Predicate} (hc : post ∈ f.post) (numeric : post.fields = none)
    {args : List Result} (hargs : ArgsAdmitted file f f.params args) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args)
      f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsWith post (bindParams f.params args) y := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).2 f mem
  have perClause := List.flatMap_eq_nil_iff.mp
    (by simpa only [postErrors, postChecks, checkGuarantee, noRanges, Bool.false_eq_true, ↓reduceIte, List.filterMap_flatMap] using checked) post hc
  have many : (manyCheck file f post).error? = none := by
    revert perClause
    cases hp : f.params with
    | nil =>
      simp only [numeric, hp]
      intro h
      cases e : (manyCheck file f post).error? <;> simp_all
    | cons q rest =>
      cases rest with
      | nil => exact absurd hp (notOne q)
      | cons q' rest' =>
        simp only [numeric, hp]
        intro h
        cases e : (manyCheck file f post).error? <;> simp_all
  exact manyCheck_sound many hargs he

/-- For each admitted input a verified function with a postcondition, and no field
ranges, has a result in the reference semantics, and every such result satisfies
the clause. -/
theorem verified_returns {file : File} (valid : Valid file) (ok : verify file = [])
    {name : String} {f : FnDecl} (found : file.fnNamed? name = some f) {p : ParamDecl} (hp : f.params = [p])
    {post : Predicate} (hc : post ∈ f.post) (numeric : post.fields = none) {x : Int}
    (hx : Admitted (file.integerStorage ((f.params.head?.map (·.type.text)).getD "")) f.pre x)
    (inRange : ∀ t, file.typeNamed? p.type.text = some t → t.admits x = true)
    (noRanges : usesFieldRanges file f = false) :
    let returns := EvaluatesBody file (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text
    (∃ r, returns r) ∧ (∀ r, returns r → ∃ y, r = .number y ∧ HoldsFor post x y) := by
  have mem : f ∈ file.fns := List.mem_of_find?_eq_some found
  have hf := valid.2.2.2.2.2.2.2.2.1 f mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, clauses, _⟩ := hf
  have hpresent : f.post.isEmpty = false := by
    cases h : f.post <;> simp_all
  have noMixed : usesMixedRequirements file f = false := by
    cases h : usesMixedRequirements file f
    · rfl
    · simp [ValidClauses, noRanges, h] at clauses
      have bad := clauses.2 post hc
      simp [fieldClauseOK, numeric] at bad
  have noFields : f.post.any (·.fields.isSome) = false := by
    cases h : f.post.any (·.fields.isSome)
    · rfl
    · simp [ValidClauses, noRanges, noMixed, h] at clauses
      have bad := clauses.2 post hc
      simp [fieldClauseOK, numeric] at bad
  simp only [ValidClauses, noRanges, noMixed, noFields, Bool.false_eq_true, ↓reduceIte, hpresent, Bool.not_false,
    Bool.or_true] at clauses
  rw [hp] at clauses
  have hshape : ShapeArgs file [.number x] f.params := by
    rw [hp]
    refine .cons ?_ .nil
    have ht := clauses.2.1
    unfold intBacked at ht
    split at ht <;> try contradiction
    rename_i _ rep _ _ _ typeFound
    have declared := inRange _ typeFound
    refine .number typeFound rfl ?_
    by_cases wide : rep.text = "long"
    · have representation := isLong_of_stored typeFound rfl wide
      have admitted : Admitted "long" f.pre x := by
        simpa [hp, File.integerStorage, representation] using hx
      have fits : InSignedLong x := ⟨admitted.1, admitted.2.1⟩
      simp [storedNumberAdmitted, declared, wide, fits]
    · simp [storedNumberAdmitted, declared, wide, ht]
  obtain ⟨r, hr, _⟩ := valid_nodeOK file valid (.fn name) f found clauses.1 _ hshape
  exact ⟨⟨r, hr⟩, fun _ he => verified_return_result ok mem noRanges hp hc numeric (by simpa [hp] using hx) (inTypeRange_of_admits inRange) he⟩

/-- A verified field equality preserves the named input field on every evaluated return. -/
theorem verified_field_return {file : File} {f : FnDecl} {c : Predicate} {out input root : Name}
    {withMatch : Bool} {env : Env} {original r : Result}
    (ok : verify file = []) (mem : f ∈ file.fns) (hc : c ∈ f.post)
    (fields : c.fields = some (out, input)) (copy : c.addend = none) (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original)
    (present : ∃ v, original.project [input] = some v) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).2 f mem
  have perClause := List.flatMap_eq_nil_iff.mp
    (by simpa only [postErrors, postChecks, checkGuarantee, List.filterMap_flatMap] using checked) c hc
  simp only [fields, copy, List.filterMap_cons, List.filterMap_nil] at perClause
  have hcheck : (fieldPostCheck file f c out input).error? = none := by
    cases h : (fieldPostCheck file f c out input).error? <;> simp_all
  exact fieldPostCheck_sound hcheck param ev bound present

/-- Recover the field-sum guarantee from a successful file verification. -/
theorem verified_field_addition {file : File} {f : FnDecl} {c : Predicate} {out input root : Name}
    {a : FieldAddend} {withMatch : Bool} {env : Env} {original r : Result} {x y : Int}
    (ok : verify file = []) (mem : f ∈ file.fns) (hc : c ∈ f.post)
    (fields : c.fields = some (out, input)) (addition : c.addend = some a)
    (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (source : env.lookup root.text = some original)
    (left : original.project [input] = some (.number x))
    (right : addendValue env a = some (.number y))
    (admitted : ∀ pre ∈ f.pre, matchesSumRequirement root input a pre = true → Holds pre (x + y))
    (addendAdmitted : ∀ pre ∈ f.pre, matchesAddendRequirement a pre = true → Holds pre y)
    (bounds : ∀ ty op, postFieldAddition file f c out input a = some (ty, op) →
      (integerBounds (file.integerStorage ty)).contains (.number x) ∧
      (addendBounds (file.integerStorage ty) a).contains (.number y)) :
    r.project [out] = some (.number (x + y)) := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).2 f mem
  have perClause := List.flatMap_eq_nil_iff.mp
    (by simpa only [postErrors, postChecks, checkGuarantee, List.filterMap_flatMap] using checked) c hc
  simp [fields, addition] at perClause
  exact fieldAdditionCheck_sound perClause param ev source left right admitted addendAdmitted bounds

-- #region verified-conversions
/-- K8: in a verified file, a function that converts into a type with a range
finishes on every argument of its parameters' shapes that meets its requirements,
so each conversion it runs lands in its type's range (notebook:
reference/conversions). -/
theorem verified_conversions {file : File} (ok : verify file = []) {f : FnDecl} (mem : f ∈ file.fns)
    (ranged : rangedConversions file f ≠ []) {args : List Result}
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) :
    ∃ r, SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r := by
  have clean : conversionErrors file = [] :=
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).2).1
  have passed : conversionOutcome file f = none := by
    unfold conversionErrors at clean
    exact List.filterMap_eq_nil_iff.mp clean f mem
  exact conversionOutcome_sound passed ranged shapes meets
-- #endregion verified-conversions

end Verification
end Buttermilk
