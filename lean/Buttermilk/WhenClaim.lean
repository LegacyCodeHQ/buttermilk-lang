import Buttermilk.RelationalReturns
import Buttermilk.EachCondition

/-!
# A comparison owed under a condition

`ensures result >= today when milestone.progress == open` (notebook:
reference/verification, A comparison under a condition). The result is compared with a
part of a parameter on every path but those whose branches rule the condition out. The
condition is read as it is for a list's items, with the result in place of the item.
-/

namespace Buttermilk.Verification.WhenClaim

open EachCondition (Cond Names Ways condOf condOf_sound branchWays armFact branchWays_sound armFact_sound)
open RelationalReturns (Context Goal BindingModels provesBody provesBody_sound bodyDepth)

/-- Whether what the steps return has the comparison, on every path that `known` does
not rule the condition out on. -/
private def owed (file : File) (facts : BindingFacts) (goal : Goal) (cond : Cond) (ty : String) :
    Nat → Context → Names → Ways → List Step → Value → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, ctx, names, known, steps, ret =>
    known.refute cond || provesBody file facts goal ty ctx ret steps ||
    match steps, ret with
    | .bind n t v :: rest, ret =>
      n.text != goal.right.text &&
        owed file facts goal cond ty fuel (ctx.bind file facts n t v) (names.bind file n.text t.text v) known rest ret
    | [], .ifValue op left right operandType yes no _ =>
      owed file facts goal cond ty fuel (ctx.refine file operandType op.op true left right) names
          ((branchWays file names 64 op.op operandType left right true).both known) (yes.steps.getD []) yes.result &&
        owed file facts goal cond ty fuel (ctx.refine file operandType op.op false left right) names
          ((branchWays file names 64 op.op operandType left right false).both known) (no.steps.getD []) no.result
    | [], .matchValue subject [] arms _ =>
      arms.all fun arm => owed file facts goal cond ty fuel ctx names (Ways.both [armFact names subject.text arm.tag.text] known)
        (arm.steps.getD []) arm.result
    | _, _ => false

/-- The comparison and the condition it is owed under. An amount added to the right side
is not read here. -/
def goalFor (file : File) (f : FnDecl) (c : Claim) : Option (Goal × Cond) :=
  match c.each, c.given with
  | none, some condition =>
    match RelationalReturns.goalFor file f { c with given := none }, condOf file f "result" f.result.text condition with
    | some goal, some cond =>
      match goal.offset with
      | .none => if cond.inputs.all (fun name => (f.params.find? (·.name.text == name)).isSome) then some (goal, cond) else none
      | _ => none
    | _, _ => none
  | _, _ => none

private def inputNames (cond : Cond) : Names := cond.inputs.map fun name => (name, .input name [])

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun (goal, cond) =>
    owed file (Relations.bindingFacts file claims) goal cond f.result.text (bodyDepth f.steps f.returnValue)
      (RelationalReturns.inputs file f) (inputNames cond) [[]] f.steps f.returnValue

private theorem owed_sound {file : File} {facts : BindingFacts} (helpers : BindingModels file facts)
    {inputs : Env} {v : Result} {y : Int} {goal : Goal} {cond : Cond} {ty : String} (plain : goal.offset = .none)
    (holds : cond.value file inputs v = true) :
    ∀ fuel {ctx : Context} {env : Env} {names : Names} {known steps ret r}, ctx.Models env → names.Hold file inputs env v →
      known.Hold file inputs v → goal.target.read env = some (.number y) →
      owed file facts goal cond ty fuel ctx names known steps ret = true →
      SourceEvaluatesBody file true env steps ret ty r →
      ∃ x, r.project goal.selected = some (.number x) ∧ Relations.compare goal.comparison x y = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [owed] at ok
  | fuel + 1, ctx, env, names, known, steps, ret, r, models, held, said, right, ok, run => by
    unfold owed at ok
    simp only [Bool.or_eq_true] at ok
    rcases ok with (ruled | proved) | ok
    · rw [Ways.refute_sound ruled said] at holds
      contradiction
    · obtain ⟨x, shift, result, amount, compared⟩ := provesBody_sound helpers models right proved run
      have zero : 0 = shift := by simpa [plain, RelationalOffsets.Offset.read] using amount
      exact ⟨x, result, by simpa [← zero] using compared⟩
    · split at ok
      · simp only [Bool.and_eq_true, bne_iff_ne] at ok
        cases run with
        | bind evaluated body =>
          refine owed_sound helpers plain holds fuel (models.bind helpers evaluated) (held.bind evaluated) said ?_ ok.2 body
          simpa [Goal.target, RelationalGuards.Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm ok.1)] using right
      · simp only [Bool.and_eq_true] at ok
        cases run with
        | ret ev =>
          cases ev with
          | ifValue _ first second body =>
            dsimp only at body
            split at body
            · rename_i taken
              exact owed_sound helpers plain holds fuel (models.refine first second taken) held
                ((branchWays_sound held _ first second taken).both said) right ok.1 body
            · rename_i skipped
              have skipped := Bool.eq_false_iff.mpr skipped
              exact owed_sound helpers plain holds fuel (models.refine first second skipped) held
                ((branchWays_sound held _ first second skipped).both said) right ok.2 body
      · cases run with
        | ret ev =>
          cases ev with
          | matchLocal _ subject chosen branch =>
            have tag := List.find?_some chosen
            simp only [beq_iff_eq] at tag
            exact owed_sound helpers plain holds fuel models held
              (Ways.Hold.both ⟨_, List.mem_singleton_self _, armFact_sound held (tag ▸ subject)⟩ said) right
              (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some chosen)) branch
          | matchGlobal _ missing _ _ chosen branch =>
            exact owed_sound helpers plain holds fuel models held
              (Ways.Hold.both ⟨_, List.mem_singleton_self _, EachCondition.armFact_unread held missing⟩ said) right
              (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some chosen)) branch
      · contradiction

/-- A proved comparison holds on every input its condition does. -/
theorem proves_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim} {args : List Result}
    {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (answers : ∀ condition, c.given = some condition →
      EachCondition.ConditionAnswers file (("result", r) :: bindParams f.params args) condition) (helpers : BindingModels file (Relations.bindingFacts file claims))
    (checked : proves file claims f c = true) (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    c.each = none ∧ expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  unfold proves goalFor at checked
  split at checked
  case h_2 => simp at checked
  rename_i condition single when
  split at checked
  case h_2 => simp at checked
  rename_i goal cond chosen conditions
  split at checked
  case h_2 => simp at checked
  rename_i plain
  split at checked
  case isFalse => simp at checked
  rename_i bound
  simp only [Option.any_some] at checked
  refine ⟨single, ?_⟩
  obtain ⟨_, holds, subject, distinct, typed, _⟩ := RelationalReturns.goalFor_details chosen
  have holds : c.holds = .compare (.path goal.subject goal.selected) goal.comparison (.path goal.right goal.parts) := by
    simpa [plain, RelationalOffsets.Offset.apply] using holds
  obtain ⟨root, y, found, projected⟩ := OrderingClaim.inputNumber listOK shapes typed
  have read : goal.target.read (bindParams f.params args) = some (.number y) := by
    simp only [RelationalGuards.Path.read, Goal.target, found, Option.bind_some]
    rwa [projectNames (b := goal.parts) (by simp [RelationalGuards.Path.names, Function.comp_def])]
  obtain ⟨x, whole⟩ := RelationalReturns.goalFor_number listOK chosen shape
  have names : (inputNames cond).Hold file (bindParams f.params args) (bindParams f.params args) r := by
    refine ⟨nsd, fun name operand member => ?_⟩
    obtain ⟨other, read, eq⟩ := List.mem_map.mp member
    cases eq
    obtain ⟨param, declared⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp bound name read)
    obtain ⟨q, seen, _⟩ := shapedParameter shapes declared
    exact ⟨q, seen, by simp [EachCondition.Operand.result, EachCondition.named, Result.project, seen]⟩
  have answer : conditionValue file (("result", r) :: bindParams f.params args) c.holds =
      some (Relations.compare goal.comparison x y) := by
    rw [holds]
    simp only [conditionValue, claimValue, subject, List.lookup_cons, beq_self_eq_true, whole, Option.map_some,
      beq_eq_false_iff_ne.mpr distinct, found, projected, ClaimValue.ofResult]
    cases goal.comparison <;> simp [compareClaim, Relations.compare, RelationalGuards.compare]
  have value := condOf_sound (.whole f args r) listOK nsd shapes shape (answers _ when) conditions
  cases met : cond.value file (bindParams f.params args) r with
  | false => simp [expressionTrue, when, value, met, answer]
  | true =>
    obtain ⟨x', result, compared⟩ := owed_sound helpers plain met _ models names ⟨[], by simp, by simp⟩ read checked run
    simp only [whole, Option.some.injEq, Result.number.injEq] at result
    simp [expressionTrue, when, value, met, answer, result, compared]

end Buttermilk.Verification.WhenClaim
