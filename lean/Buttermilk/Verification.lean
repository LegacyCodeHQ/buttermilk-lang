import Buttermilk.Precondition
import Buttermilk.Postcondition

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
  (Verification.checks file).filterMap Verification.Check.error?

namespace Verification

theorem verify_errors (file : File) :
    verify file = preErrors file ++ file.fns.flatMap (postErrors file) := by
  simp only [verify, checks, preErrors, List.filterMap_append, List.filterMap_flatMap]
  rfl

/-- Every accepted obligation holds in all environments its bindings describe. -/
theorem verified_calls {withMatch : Bool} {file : File} (ok : verify file = [])
    (o : Obligation) (mem : o ∈ obligations file) {env : Env} {r : Result}
    (hs : Models o.scope env) (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x :=
  preconditions_sound file (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).1 o mem hs he

/-- A checked guarantee holds for every source result, including one computed
by a pure match. -/
theorem verified_return_result {withMatch : Bool} {file : File} (ok : verify file = [])
    {f : FnDecl} (mem : f ∈ file.fns) {p : ParamDecl} (params : f.params = [p])
    {post : Predicate} (hc : f.post = some post) (numeric : post.fields = none) {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text r) : ∃ y, r = .number y ∧ HoldsFor post x y := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).2 f mem
  simp only [postErrors, postChecks, params, hc, numeric, List.filterMap_cons, List.filterMap_nil] at checked
  have hcheck : (postCheck file f p post).error? = none := by
    cases h : (postCheck file f p post).error? <;> simp_all
  exact postCheck_sound hcheck params hc hx he

/-- For each admitted input a verified function with a postcondition has a
result in the reference semantics, and every such result satisfies the clause. -/
theorem verified_returns {file : File} (valid : Valid file) (ok : verify file = [])
    {name : String} {f : FnDecl} (found : file.fnNamed? name = some f)
    {post : Predicate} (hc : f.post = some post) (numeric : post.fields = none) {x : Int}
    (hx : Admitted (file.integerStorage ((f.params.head?.map (·.type.text)).getD "")) f.pre x) :
    let returns := EvaluatesBody file (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text
    (∃ r, returns r) ∧ (∀ r, returns r → ∃ y, r = .number y ∧ HoldsFor post x y) := by
  have mem : f ∈ file.fns := List.mem_of_find?_eq_some found
  have hf := valid.2.2.2.2.2.2.2.2.1 f mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, clauses, _⟩ := hf
  simp only [ValidClauses, hc, numeric, Option.any, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.or_true, ↓reduceIte] at clauses
  split at clauses <;> try contradiction
  rename_i p hp
  have hshape : ShapeArgs file [.number x] f.params := by
    rw [hp]
    refine .cons ?_ .nil
    have ht := clauses.2.1
    unfold intBacked at ht
    split at ht <;> try contradiction
    exact .number (by assumption) rfl
  obtain ⟨r, hr, _⟩ := valid_nodeOK file valid (.fn name) f found clauses.1 _ hshape
  exact ⟨⟨r, hr⟩, fun _ he => verified_return_result ok mem hp hc numeric (by simpa [hp] using hx) he⟩

/-- A verified field equality holds on every evaluated return. -/
theorem verified_field_return {file : File} {f : FnDecl} {c : Predicate} {out input root : Name}
    {withMatch : Bool} {env : Env} {original r : Result}
    (ok : verify file = []) (mem : f ∈ file.fns) (hc : f.post = some c)
    (fields : c.fields = some (out, input)) (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ((verify_errors file) ▸ ok)).2 f mem
  simp only [postErrors, postChecks, hc, fields, List.filterMap_cons, List.filterMap_nil] at checked
  have hcheck : (fieldPostCheck f c out input).error? = none := by
    cases h : (fieldPostCheck f c out input).error? <;> simp_all
  exact fieldPostCheck_sound hcheck param ev bound

end Verification
end Buttermilk
