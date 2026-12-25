import Buttermilk.ChoiceClaim

/-! Follow the fields of one eligible row through a choice fold. -/

namespace Buttermilk.Verification.ChoiceRowWitness

open EachCondition (Cond Names Ways branchWays branchWays_sound)

structure Plan where
  input : Name
  missing : Name
  selected : Name
  fields : List (Name × Name)
  eligible : Cond

def Witness (file : File) (plan : Plan) (inputs : List (String × Result))
    (rows : List Result) (result : Result) : Prop :=
  result = .tag plan.missing.text [] ∨
    ∃ fields, result = .tag plan.selected.text fields ∧
      ∃ row ∈ rows, plan.eligible.value file inputs row = true ∧
        ∀ pair ∈ plan.fields, result.project [pair.1] = row.project [pair.2]

private def copies (file : File) (type : String) (tag : Name) (fields : List (Name × Value))
    (source field output : Name) : Bool :=
  (RelationalGuards.fieldSite output fields (file.choicePartTypes type tag.text)).any fun
    | (.path name [part], _) => name.text == source.text && part.text == field.text
    | _ => false

private theorem copies_sound {file : File} {type : String} {env : List (String × Result)}
    {written : List (Name × Value)} {fields : List (String × Result)} {tag source field output : Name}
    {original : Result} (bound : env.lookup source.text = some original)
    (checked : copies file type tag written source field output = true)
    (run : SourceEvaluatesFields file true env written (file.choicePartTypes type tag.text) fields) :
    ∃ part, (Result.tag tag.text fields).project [output] = some part ∧
      original.project [field] = some part := by
  obtain ⟨⟨value, ty⟩, found, path⟩ := (Option.any_eq_true ..).mp checked
  split at path
  next _ _ _ shape =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj shape
    simp only [Bool.and_eq_true, beq_iff_eq] at path
    obtain ⟨part, read, evaluated⟩ := RelationalGuards.fieldSite_sound run found
    cases evaluated with
    | param _ lookup projected _ =>
      rw [path.1, bound] at lookup
      cases lookup
      rw [projectNames (b := [field]) (by simp [path.2])] at projected
      exact ⟨part, by simp [Result.project, read], projected⟩
    | value _ missing _ _ _ _ => rw [path.1, bound] at missing; contradiction
  next => contradiction

private def factsEstablish (facts : List EachCondition.Fact) : Cond → Bool
  | .always => true
  | .atom a => facts.any fun fact => fact.truth && decide (fact.atom = a)
  | .both a b => factsEstablish facts a && factsEstablish facts b
  | .either a b => factsEstablish facts a || factsEstablish facts b

private theorem factsEstablish_sound {file : File} {inputs : List (String × Result)}
    {row : Result} {facts : List EachCondition.Fact}
    (holds : ∀ fact ∈ facts, fact.Holds file inputs row) :
    ∀ cond, factsEstablish facts cond = true → cond.value file inputs row = true
  | .always, _ => rfl
  | .atom a, checked => by
    obtain ⟨fact, member, accepted⟩ := List.any_eq_true.mp checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    simpa [Cond.value, EachCondition.Fact.Holds, accepted.2, accepted.1] using holds fact member
  | .both a b, checked => by
    simp only [factsEstablish, Bool.and_eq_true] at checked
    simp [Cond.value, factsEstablish_sound holds a checked.1, factsEstablish_sound holds b checked.2]
  | .either a b, checked => by
    simp only [factsEstablish, Bool.or_eq_true] at checked
    rcases checked with left | right
    · simp [Cond.value, factsEstablish_sound holds a left]
    · simp [Cond.value, factsEstablish_sound holds b right]

private def establishes (ways : Ways) (cond : Cond) : Bool :=
  ways.all (fun facts => factsEstablish facts cond)

private theorem establishes_sound {file : File} {inputs : List (String × Result)} {row : Result}
    {ways : Ways} {cond : Cond} (checked : establishes ways cond = true)
    (holds : ways.Hold file inputs row) : cond.value file inputs row = true := by
  obtain ⟨facts, member, known⟩ := holds
  exact factsEstablish_sound known cond (List.all_eq_true.mp checked facts member)

private def turn (file : File) (plan : Plan) (item acc : Name) (type : String) (names : Names) :
    Nat → Ways → Value → Bool
  | 0, _, _ => false
  | depth + 1, known, value =>
    match value with
    | .path name [] =>
      (name.text == acc.text && (choiceOf? file type name.text).isNone) || (name.text == plan.missing.text && (choiceOf? file type name.text).isSome)
    | .tag tag fields =>
      tag.text == plan.selected.text &&
        ((establishes known plan.eligible &&
          plan.fields.all (fun (output, input) => copies file type tag fields item input output)) ||
        plan.fields.all (fun (output, _) => copies file type tag fields acc output output))
    | .ifValue op a b ty yes no _ =>
      (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty &&
        turn file plan item acc type names depth ((branchWays file names 64 op.op ty a b true).both known) yes.result &&
        turn file plan item acc type names depth ((branchWays file names 64 op.op ty a b false).both known) no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm => (arm.steps.getD []).isEmpty && turn file plan item acc type names depth known arm.result
    | _ => false

private theorem turn_sound {file : File} {plan : Plan} {item acc : Name} {type : String}
    {names : Names} {inputs : List (String × Result)} {rows : List Result} {row state : Result}
    (member : row ∈ rows) (prior : Witness file plan inputs rows state)
    (mapped : plan.fields ≠ []) :
    ∀ depth {env value result known}, env.lookup item.text = some row → env.lookup acc.text = some state →
      names.Hold file inputs env row → known.Hold file inputs row →
      turn file plan item acc type names depth known value = true →
      SourceEvaluates file true env value type result →
      Witness file plan inputs rows result := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _ checked; contradiction
  | succ depth ih =>
    intro env value result known rowBound stateBound held facts checked run
    simp only [turn] at checked
    split at checked
    next name =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists,
        Option.isNone_iff_eq_none] at checked
      cases run with
      | tagAlone found =>
        rcases checked with retained | ⟨missing, _⟩
        · rw [retained.2] at found
          contradiction
        · exact Or.inl (by rw [missing])
      | param bare found projected _ =>
        rcases checked with retained | ⟨_, tag, present⟩
        · rw [retained.1, stateBound] at found
          cases found
          simp only [Result.project, Option.some.injEq] at projected
          cases projected
          exact prior
        · rw [bare rfl] at present
          contradiction
      | value bare missing _ _ _ _ =>
        rcases checked with retained | ⟨_, tag, present⟩
        · rw [retained.1, stateBound] at missing
          contradiction
        · rw [bare rfl] at present
          contradiction
    next tag fields =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at checked
      cases run with
      | tag stored =>
        rename_i storedFields
        refine Or.inr ⟨storedFields, by rw [checked.1], ?_⟩
        rcases checked.2 with ⟨eligible, copied⟩ | copied
        · refine ⟨row, member, establishes_sound eligible facts, ?_⟩
          intro pair inPlan
          obtain ⟨_, output, input⟩ := copies_sound rowBound (copied pair inPlan) stored
          exact output.trans input.symm
        · rcases prior with missing | ⟨previous, stateTag, chosen, present, eligibility, projections⟩
          · obtain ⟨pair, present⟩ := List.exists_mem_of_ne_nil _ mapped
            obtain ⟨_, _, impossible⟩ := copies_sound stateBound (copied pair present) stored
            simp [missing, Result.project, List.lookup] at impossible
          · refine ⟨chosen, present, eligibility, ?_⟩
            intro pair inPlan
            obtain ⟨_, output, input⟩ := copies_sound stateBound (copied pair inPlan) stored
            exact output.trans (input.symm.trans (projections pair inPlan))
    next op left right operand yes no pos =>
      simp only [Bool.and_eq_true, and_assoc, List.isEmpty_iff] at checked
      obtain ⟨yesSteps, noSteps, yesTurn, noTurn⟩ := checked
      cases run with
      | ifValue _ first second selected =>
        dsimp only at selected
        split at selected
        · rename_i decision
          rw [yesSteps] at selected
          cases selected with
          | ret evaluated =>
            exact ih rowBound stateBound held
              ((branchWays_sound held _ first second decision).both facts) yesTurn evaluated
        · rename_i decision
          rw [noSteps] at selected
          cases selected with
          | ret evaluated =>
            exact ih rowBound stateBound held
              ((branchWays_sound held _ first second (Bool.eq_false_iff.mpr decision)).both facts) noTurn evaluated
    next subject arms pos =>
      have proveArm {arm : MatchArm Value} (member : arm ∈ arms)
          (branch : SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type result) :
          Witness file plan inputs rows result := by
        have valid := List.all_eq_true.mp checked arm member
        simp only [Bool.and_eq_true, List.isEmpty_iff] at valid
        rw [valid.1] at branch
        cases branch with
        | ret evaluated => exact ih rowBound stateBound held facts valid.2 evaluated
      cases run with
      | matchLocal _ _ arm branch => exact proveArm (List.mem_of_find?_eq_some arm) branch
      | matchGlobal _ _ _ _ arm branch => exact proveArm (List.mem_of_find?_eq_some arm) branch
    next => contradiction

private theorem fold_sound {file : File} {fn : FnDecl} {args : List Result} {plan : Plan}
    {item accumulator : Name} {body : ConditionalBranch Value} {rows : List Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (apart : item.text ≠ accumulator.text) (mapped : plan.fields ≠ [])
    (steps : body.steps.getD [] = [])
    (checked : turn file plan item accumulator fn.result.text (ChoiceClaim.turnNames fn item accumulator)
      64 [[]] body.result = true) :
    ∀ {remaining state result}, (∀ row ∈ remaining, row ∈ rows) →
      Witness file plan (bindParams fn.params args) rows state →
      SourceEvaluatesFor file true (bindParams fn.params args) item.text accumulator.text body
        fn.result.text (.items remaining) state result →
      Witness file plan (bindParams fn.params args) rows result := by
  intro remaining
  induction remaining with
  | nil =>
    intro state result _ prior run
    cases run with
    | done => exact prior
    | next advanced => simp [ForCursor.advance] at advanced
  | cons row remaining ih =>
    intro state result members prior run
    cases run with
    | done complete => simp [ForCursor.advance] at complete
    | next advanced first rest =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advanced
      obtain ⟨rfl, rfl⟩ := advanced
      rw [steps] at first
      cases first with
      | ret evaluated =>
        have next := turn_sound (members row (by simp)) prior mapped 64
          (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart]) (by simp)
          (ChoiceClaim.turnNames_hold nsd shapes apart) ⟨[], by simp, by simp⟩ checked evaluated
        exact ih (fun r hr => members r (List.mem_cons_of_mem _ hr)) next rest

def checks (file : File) (fn : FnDecl) (plan : Plan) : Bool :=
  match fn.steps, fn.returnValue with
  | [], .forValue item (.path input []) collectionType accumulator (.path initial []) body _ =>
    input.text == plan.input.text && (choiceOf? file collectionType input.text).isNone &&
      initial.text == plan.missing.text && (choiceOf? file fn.result.text initial.text).isSome &&
      item.text != accumulator.text && !(plan.fields.isEmpty) && (body.steps.getD []).isEmpty &&
      turn file plan item accumulator fn.result.text (ChoiceClaim.turnNames fn item accumulator)
        64 [[]] body.result
  | _, _ => false

/-- The selected branch corresponds to an eligible input row. If it carries
several fields, all of them are transferred from the same row. -/
theorem checks_sound {file : File} {fn : FnDecl} {plan : Plan} {args rows : List Result}
    {result : Result} (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : checks file fn plan = true)
    (input : (bindParams fn.params args).lookup plan.input.text = some (.list rows))
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    Witness file plan (bindParams fn.params args) rows result := by
  unfold checks at checked
  split at checked
  next item collection collectionType accumulator seed body pos steps returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, List.isEmpty_iff,
      Option.isNone_iff_eq_none, Option.isSome_iff_exists] at checked
    obtain ⟨named, plain, missing, ⟨tag, tagFound⟩, apart, mapped, bodySteps, validTurn⟩ := checked
    rw [steps, returned] at run
    cases run with
    | ret evaluated =>
      cases evaluated with
      | forValue _ source cursor seedRun folded =>
        have read := RelationalGuards.read_bound_path plain (named.symm ▸ input) source
        simp only [Result.project, Option.some.injEq] at read
        subst_vars
        simp only [ForCursor.ofResult, Option.some.injEq] at cursor
        subst_vars
        have initial {state} (seedRun : SourceEvaluates file true (bindParams fn.params args)
            (.path seed []) fn.result.text state) :
            Witness file plan (bindParams fn.params args) rows state := by
          cases seedRun with
          | tagAlone => exact Or.inl (by rw [missing])
          | param bare => rw [bare rfl] at tagFound; contradiction
          | value bare => rw [bare rfl] at tagFound; contradiction
        have hasFields : plan.fields ≠ [] := by simpa using mapped
        exact fold_sound nsd shapes apart hasFields bodySteps validTurn (fun _ h => h) (initial seedRun) folded
  next => contradiction

end Buttermilk.Verification.ChoiceRowWitness
