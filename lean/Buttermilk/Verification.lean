import Buttermilk.Precondition
import Buttermilk.Postcondition

/-! Compile-time verification after ordinary validity checking, before IR lowering. -/

namespace Buttermilk

/-- Verify each declaration once. The same gate protects the checker, language
server, reference runner and every target. -/
def verify (file : File) : List Error :=
  Verification.preErrors file ++ file.fns.flatMap (Verification.composedPostErrors file)

namespace Verification

/-- Every accepted obligation holds in all environments its bindings describe. -/
theorem verified_calls {file : File} (ok : verify file = [])
    (o : Obligation) (mem : o ∈ obligations file) {env : Env} {r : Result}
    (hs : Models o.scope env) (he : Evaluates file env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x :=
  preconditions_sound file (List.append_eq_nil_iff.mp ok).1 o mem hs he

/-- For each admitted input a verified function with a postcondition has a
result in the reference semantics, and every such result satisfies the clause. -/
theorem verified_returns {file : File} (valid : Valid file) (ok : verify file = [])
    {name : String} {f : FnDecl} (found : file.fnNamed? name = some f)
    {post : Predicate} (hc : f.post = some post) {x : Int} (hx : Admitted f.pre x) :
    let returns := EvaluatesBody file (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text
    (∃ r, returns r) ∧ (∀ r, returns r → ∃ y, r = .number y ∧ Holds post y) := by
  have mem : f ∈ file.fns := List.mem_of_find?_eq_some found
  have hf := valid.2.2.2.2.2.2.2.2.1 f mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, clauses, _⟩ := hf
  simp only [ValidClauses, hc, Option.isSome_some, Bool.or_true, ↓reduceIte] at clauses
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
  have checked := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).2 f mem
  refine ⟨⟨r, hr⟩, fun _ he => ?_⟩
  simp only [composedPostErrors, hp, hc] at checked
  split at checked
  · exact forwards_sound _ hp (by assumption) hx he
  · exact postcondition_sound checked hp hc hx he

end Verification
end Buttermilk
