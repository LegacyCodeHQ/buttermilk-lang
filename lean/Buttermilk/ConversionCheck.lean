import Buttermilk.Claims
import Buttermilk.Conversion

/-!
# Proving a conversion lands in its range (K8)

A conversion into a type with a range, `Minute(minute / length * length)`, gives
its number the type only when the range admits it: a conversion outside it does
not evaluate (`SourceEvaluates.convert`). So a function whose conversions all land
in range is a function that finishes. The check runs the function on every input
it admits, as a guarantee is proved by every input (notebook:
reference/conversions, reference/verification), and it fails when any run does
not finish.

What is proved, `conversionOutcome_sound`: when the check passes, the function
finishes on every argument of its parameters' shapes that meets its requirements,
so every conversion it runs lands in its type's range.
-/

namespace Buttermilk.Verification

/-- The conversions in a function into a type with a range, at the type's name. -/
def rangedConversions (file : File) (f : FnDecl) : List Name :=
  (f.unwrappings file).filterMap fun
    | .converts type => if ((file.typeNamed? type.text).bind (·.limits)).isSome then some type else none
    | .reads .. => none

/-- Whether the function, run on arguments, finishes. -/
def finishesOn (file : File) (f : FnDecl) (args : List Result) : Bool :=
  (evalSourceBody file true claimFuel (bindParams f.params args) f.steps f.returnValue f.result.text).isSome

/-- K8 for one function: nothing, when it has no conversion into a type with a range
or when it finishes on every input it admits; otherwise why not. -/
def conversionOutcome (file : File) (f : FnDecl) : Option Error :=
  match rangedConversions file f with
  | [] => none
  | target :: _ =>
    let bad := fun (why : String) => some {
      id := ErrorId.K8, position := target.position, found := Found.text target.text
      message := s!"cannot prove that `{target.text}(…)` in `{f.name.text}` lands in `{target.text}`'s range: {why}"
      fix := "narrow the inputs with `requires`, or convert into a type that holds every result" }
    if !f.needs.isEmpty then bad "it needs a platform, so the check cannot run it on each input"
    else if !f.pre.all plainRequirement then
      bad "a requirement it has is not a bound on one parameter, which the check runs"
    else
      match f.params.mapM (fun p => domainOf file p.type.text) with
      | none =>
        bad "a parameter takes too many values to run the function on each; give it a type with a range or with choices"
      | some ds =>
        let count := (ds.map List.length).foldl (· * ·) 1
        if maxInputs < count then
          bad s!"its parameters take {count} values together, more than the {maxInputs} the check runs"
        else
          match (product ds).find? (fun args => requirementsHold f args && !finishesOn file f args) with
          | none => none
          | some args =>
            bad s!"for {argsText f args} it does not finish: a conversion leaves its type's range, or a divisor is zero"

/-- K8 for every function. -/
def conversionErrors (file : File) : List Error :=
  file.fns.filterMap (conversionOutcome file)

/-- A function that passes K8 and converts into a type with a range finishes on
every argument of its parameters' shapes that meets its requirements, so each
conversion it runs lands in its type's range. -/
theorem conversionOutcome_sound {file : File} {f : FnDecl} (ok : conversionOutcome file f = none)
    (ranged : rangedConversions file f ≠ []) {args : List Result}
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) :
    ∃ r, SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r := by
  unfold conversionOutcome at ok
  split at ok
  · exact absurd ‹rangedConversions file f = []› ranged
  · dsimp only at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    · rename_i ds hds
      split at ok
      · cases ok
      · split at ok
        · rename_i none_found
          have member := mem_product (args_in_domains shapes hds)
          have finishes : finishesOn file f args = true := by
            have := List.find?_eq_none.mp none_found args member
            simp only [meets, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true] at this
            simpa using this
          unfold finishesOn at finishes
          obtain ⟨r, ran⟩ := Option.isSome_iff_exists.mp finishes
          exact ⟨r, evalSourceBody_sound file true claimFuel _ _ _ _ _ ran⟩
        · cases ok

end Buttermilk.Verification
