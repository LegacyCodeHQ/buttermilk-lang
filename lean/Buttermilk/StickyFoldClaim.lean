import Buttermilk.Claims

/-!
# A kept tag, proved against the source semantics

`claimOutcome_sound` reads results through an evaluator that does not run a
`for`, so it says nothing about a fold. This theorem uses the source semantics,
which does: when K9 accepts a claim, it holds for every run of the function on
arguments of its parameters' shapes, whatever the number of items.
-/

namespace Buttermilk.Verification

open Buttermilk.Source

/-- A bound parameter is one of the parameters, with that parameter's shape. -/
theorem lookup_bindParams_shape {file : File} {name : String} {a : Result} :
    ∀ {args : List Result} {params : List ParamDecl}, ShapeArgs file args params →
      (bindParams params args).lookup name = some a →
      ∃ p, params.find? (·.name.text == name) = some p ∧ HasShape file a p.type.text
  | _, _, .nil, found => by simp [bindParams] at found
  | _, p :: _, .cons first rest, found => by
    simp only [bindParams, List.lookup_cons] at found
    by_cases same : name = p.name.text
    · subst same
      simp only [beq_self_eq_true, Option.some.injEq] at found
      subst found
      exact ⟨p, by simp, first⟩
    · have h1 : (name == p.name.text) = false := beq_false_of_ne same
      have h2 : (p.name.text == name) = false := beq_false_of_ne (Ne.symm same)
      simp only [h1] at found
      obtain ⟨q, hq, shape⟩ := lookup_bindParams_shape rest found
      exact ⟨q, by simp only [List.find?_cons, h2, hq], shape⟩

/-- Only a parameter's name is bound. -/
theorem lookup_bindParams_param {name : String} {a : Result} :
    ∀ {params : List ParamDecl} {args : List Result},
      (bindParams params args).lookup name = some a → params.any (·.name.text == name) = true
  | [], _, found => by simp [bindParams] at found
  | _ :: _, [], found => by simp [bindParams] at found
  | p :: ps, _ :: rs, found => by
    simp only [bindParams, List.lookup_cons] at found
    by_cases same : name = p.name.text
    · subst same; simp [List.any_cons]
    · have h1 : (name == p.name.text) = false := beq_false_of_ne same
      simp only [h1] at found
      simp [List.any_cons, lookup_bindParams_param (params := ps) (args := rs) found]

private theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o <;> simp_all

/-- A value of a type with choices is not a number. -/
theorem shape_of_choice_not_number {file : File} {type tag : String} {choice : ChoiceDecl}
    {r : Result} (hc : choiceOf? file type tag = some choice) (shape : HasShape file r type) :
    ClaimValue.ofResult r = .other r := by
  cases shape with
  | number found stored _ =>
    unfold choiceOf? at hc
    rw [found] at hc
    split at hc
    · rename_i heq; cases heq; cases stored
    · contradiction
  | _ => rfl

/-- Where K9 accepts a claim of `f`, the claim holds for every result of a run. -/
theorem keptFold_claim_sound {file : File} {f : FnDecl} {c : Claim}
    (k : keptFold? file f c = true) {args : List Result} (shapes : ShapeArgs file args f.params)
    {answers : List Answer} {depth : Nat} {calls : List Call} {r : Result}
    (shape : HasShape file r f.result.text)
    (run : RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    claimTrue file f (("result", r) :: bindParams f.params args) c = true := by
  unfold keptFold? at k
  split at k
  case h_2 => contradiction
  rename_i item collection collectionType acc start body position res tag guarded tag' hr hh hg
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, steps⟩, isResult⟩, sameStart⟩, sameTag⟩, tagNotResult⟩, startNotResult⟩,
    _⟩, tagNotParam⟩, paramOk⟩, tagOk⟩, startFree⟩, accFree⟩, bodySteps⟩, bodyKeeps⟩ := k
  have steps : f.steps = [] := List.isEmpty_iff.mp steps
  have isResult : res.text = "result" := beq_iff_eq.mp isResult
  have sameStart : guarded.text = start.text := beq_iff_eq.mp sameStart
  have sameTag : tag'.text = tag.text := beq_iff_eq.mp sameTag
  have tagNotResult : tag.text ≠ "result" := bne_iff_ne.mp tagNotResult
  have startNotResult : start.text ≠ "result" := bne_iff_ne.mp startNotResult
  have tagNotParam : f.params.any (·.name.text == tag.text) = false := by simpa using tagNotParam
  obtain ⟨param, paramFound, paramType⟩ := any_some paramOk
  have paramType : param.type.text = f.result.text := beq_iff_eq.mp paramType
  obtain ⟨choice, tagChoice, _⟩ := any_some tagOk
  have startFree : choiceOf? file f.result.text start.text = none := Option.isNone_iff_eq_none.mp startFree
  have accFree : choiceOf? file f.result.text acc.text = none := Option.isNone_iff_eq_none.mp accFree
  have bodySteps : body.steps.getD [] = [] := List.isEmpty_iff.mp bodySteps
  -- The guarded tag is the fold's only possible result once the fold starts with it.
  have tagSome : (choiceOf? file f.result.text tag.text).isSome := by simp [tagChoice]
  have tagUnbound : (bindParams f.params args).lookup tag.text = none := by
    cases found : (bindParams f.params args).lookup tag.text with
    | none => rfl
    | some _ => rw [lookup_bindParams_param found] at tagNotParam; contradiction
  have resultValue : ClaimValue.ofResult r = .other r := shape_of_choice_not_number tagChoice shape
  have holdsKnown : ∀ env, env = ("result", r) :: bindParams f.params args →
      claimValue file env (.path res []) = some (.other r) := by
    intro env henv; subst henv; simp [claimValue, isResult, Result.project, resultValue]
  have tagValue : claimValue file (("result", r) :: bindParams f.params args) (.path tag []) =
      some (.other (.tag tag.text [])) := by
    simp [claimValue, List.lookup_cons, beq_false_of_ne tagNotResult, tagUnbound]
  have hStart : List.lookup start.text (("result", r) :: bindParams f.params args) =
      (bindParams f.params args).lookup start.text := by
    simp [List.lookup_cons, beq_false_of_ne startNotResult]
  have hTag : List.lookup tag.text (("result", r) :: bindParams f.params args) = none := by
    simp [List.lookup_cons, beq_false_of_ne tagNotResult, tagUnbound]
  have taggedNone : taggedRule? f c = none := by
    simp [taggedRule?, hh, hg]
  simp only [claimTrue, taggedNone, expressionTrue, hg, hh, Option.map_some, conditionValue,
    holdsKnown _ rfl, tagValue]
  cases bound : (bindParams f.params args).lookup start.text with
  | none =>
    have differ : start.text ≠ tag.text := by
      intro same
      have named : param.name.text = start.text := by
        have h := List.find?_some paramFound
        simpa using h
      have present : f.params.any (·.name.text == tag.text) = true :=
        List.any_eq_true.mpr ⟨param, List.mem_of_find?_eq_some paramFound, by simp [named, same]⟩
      rw [present] at tagNotParam; contradiction
    simp [claimValue, sameStart, sameTag, hStart, hTag, bound, compareClaim, differ]
  | some a =>
    obtain ⟨p, hp, aShape⟩ := lookup_bindParams_shape shapes bound
    rw [paramFound] at hp; cases hp
    rw [paramType] at aShape
    have aValue : ClaimValue.ofResult a = .other a := shape_of_choice_not_number tagChoice aShape
    by_cases kept : a = .tag tag.text []
    · -- The fold starts with the tag, so it ends with it.
      rw [steps] at run
      cases run with
      | ret value =>
        rw [hr] at value
        cases value with
        | forValue _ _ _ _ initial folded =>
          have final := fold_keeps accFree tagSome bodySteps bodyKeeps folded (by
            cases initial with
            | tagAlone found => simp [found] at startFree
            | path _ read projected =>
              cases read with
              | «local» found =>
                rw [bound] at found; cases found
                simp only [Result.project, Option.some.injEq] at projected
                exact projected.symm.trans kept
              | global missing _ _ => rw [bound] at missing; contradiction)
          subst final
          simp [claimValue, sameStart, sameTag, hStart, hTag, bound, Result.project, compareClaim, kept, resultValue]
    · simp [claimValue, sameStart, sameTag, hStart, hTag, bound, Result.project, aValue, compareClaim, kept]

end Buttermilk.Verification
