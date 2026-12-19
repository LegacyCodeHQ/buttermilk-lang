import Buttermilk.Precondition
import Buttermilk.Postcondition
import Buttermilk.DivisionCheck
import Buttermilk.Claims

/-! Compile-time verification after ordinary validity checking, before IR lowering. -/

namespace Buttermilk

namespace Verification

/-- Call obligations followed by return obligations. Call after ordinary validity
checking, which establishes the signatures and resolves names. -/
def checks (file : File) : List Check :=
  preChecks file ++ file.fns.flatMap (postChecks file)

end Verification

/-- Verify contracts before lowering. Errors are the failed checks in order. -/
def verify (file : File) : List Error :=
  (Verification.checks file).filterMap Verification.Check.error? ++ Verification.divisionChecks file ++
    Verification.claimErrors file

namespace Verification

theorem verify_errors (file : File) :
    verify file = ((preErrors file ++ file.fns.flatMap (postErrors file)) ++ divisionChecks file) ++
      claimErrors file := by
  simp only [verify, checks, preErrors, List.filterMap_append, List.filterMap_flatMap, List.append_assoc]
  rfl

private theorem contractErrorsOfVerified {file : File} (ok : verify file = []) :
    preErrors file ++ file.fns.flatMap (postErrors file) = [] :=
  (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).1).1

/-- A verified file's guarantees written as expressions hold: for every argument of
each parameter's shape that meets the requirements, on every result the function
gives. -/
theorem verified_claim {file : File} (hv : Valid file) (ok : verify file = []) {f : FnDecl}
    (mem : f ∈ file.fns) {c : Claim} (hc : c ∈ f.claims) {args : List Result}
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) {r : Result}
    (he : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    claimTrue file (("result", r) :: bindParams f.params args) c = true := by
  have clean : claimErrors file = [] := (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).2
  have perClaim := List.flatMap_eq_nil_iff.mp clean f mem
  have this : (claimOutcome file f c).error? = none := by
    cases e : (claimOutcome file f c).error? with
    | none => rfl
    | some err =>
      have member : err ∈ f.claims.filterMap (fun c => (claimOutcome file f c).error?) :=
        List.mem_filterMap.mpr ⟨c, hc, e⟩
      rw [perClaim] at member
      cases member
  exact claimOutcome_sound hv this shapes meets he

/-- Every accepted obligation holds in all environments its bindings describe. -/
theorem verified_calls {withMatch : Bool} {file : File} (ok : verify file = [])
    (o : Obligation) (mem : o ∈ obligations file) (ordinary : o.receiver = none) {env : Env} {r : Result}
    (hs : Models o.scope env) (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x :=
  preconditions_sound file (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).1 o mem ordinary hs he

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
    {f : FnDecl} (mem : f ∈ file.fns) {p : ParamDecl} (params : f.params = [p])
    {post : Predicate} (hc : post ∈ f.post) (numeric : post.fields = none) {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    (inRange : InTypeRange file p.type.text x) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text r) : ∃ y, r = .number y ∧ HoldsFor post x y := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).2 f mem
  have perClause := List.flatMap_eq_nil_iff.mp
    (by simpa only [postErrors, postChecks, List.filterMap_flatMap] using checked) post hc
  simp [params, numeric] at perClause
  exact postCheck_sound perClause params hx inRange he

/-- A checked guarantee of a function whose parameters are not one holds for
every result, given arguments that meet each parameter's requirements. -/
theorem verified_return_many {withMatch : Bool} {file : File} (ok : verify file = [])
    {f : FnDecl} (mem : f ∈ file.fns) (notOne : ∀ p, f.params ≠ [p])
    {post : Predicate} (hc : post ∈ f.post) (numeric : post.fields = none)
    {args : List Result} (hargs : ArgsAdmitted file f f.params args) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args)
      f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsWith post (bindParams f.params args) y := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (contractErrorsOfVerified ok)).2 f mem
  have perClause := List.flatMap_eq_nil_iff.mp
    (by simpa only [postErrors, postChecks, List.filterMap_flatMap] using checked) post hc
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

/-- For each admitted input a verified function with a postcondition has a
result in the reference semantics, and every such result satisfies the clause. -/
theorem verified_returns {file : File} (valid : Valid file) (ok : verify file = [])
    {name : String} {f : FnDecl} (found : file.fnNamed? name = some f) {p : ParamDecl} (hp : f.params = [p])
    {post : Predicate} (hc : post ∈ f.post) (numeric : post.fields = none) {x : Int}
    (hx : Admitted (file.integerStorage ((f.params.head?.map (·.type.text)).getD "")) f.pre x)
    (inRange : ∀ t, file.typeNamed? p.type.text = some t → t.admits x = true) :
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
    · simp [ValidClauses, h] at clauses
      have bad := clauses.2 post hc
      simp [fieldClauseOK, numeric] at bad
  have noFields : f.post.any (·.fields.isSome) = false := by
    cases h : f.post.any (·.fields.isSome)
    · rfl
    · simp [ValidClauses, noMixed, h] at clauses
      have bad := clauses.2 post hc
      simp [fieldClauseOK, numeric] at bad
  simp only [ValidClauses, noMixed, noFields, Bool.false_eq_true, ↓reduceIte, hpresent, Bool.not_false,
    Bool.or_true] at clauses
  rw [hp] at clauses
  have hshape : ShapeArgs file [.number x] f.params := by
    rw [hp]
    refine .cons ?_ .nil
    have ht := clauses.2.1
    unfold intBacked at ht
    split at ht <;> try contradiction
    exact .number (by assumption) rfl (inRange _ (by assumption))
  obtain ⟨r, hr, _⟩ := valid_nodeOK file valid (.fn name) f found clauses.1 _ hshape
  exact ⟨⟨r, hr⟩, fun _ he => verified_return_result ok mem hp hc numeric (by simpa [hp] using hx) (inTypeRange_of_admits inRange) he⟩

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
    (by simpa only [postErrors, postChecks, List.filterMap_flatMap] using checked) c hc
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
    (by simpa only [postErrors, postChecks, List.filterMap_flatMap] using checked) c hc
  simp [fields, addition] at perClause
  exact fieldAdditionCheck_sound perClause param ev source left right admitted addendAdmitted bounds

end Verification
end Buttermilk
