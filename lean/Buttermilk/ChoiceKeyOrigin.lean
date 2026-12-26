import Buttermilk.RelationalGuards

/-! A key in a fold's returned choice must have come from a visited row. -/

namespace Buttermilk.Verification.ChoiceKeyOrigin

structure Plan where
  input : Name
  rowKey : Name
  choiceKey : Name

structure ProjectionPlan where
  input : Name
  rowParts : List Name
  choiceField : Name

private def origin (plan : ProjectionPlan) (rows : List Result) (result : Result) : Prop :=
  ∀ key, result.project [plan.choiceField] = some key →
    ∃ row ∈ rows, row.project plan.rowParts = some key

private def turn (file : File) (plan : ProjectionPlan) (item accumulator : Name) (type : String) :
    Nat → Value → Bool
  | 0, _ => false
  | fuel + 1, value =>
    match value with
    | .path name [] =>
      name.text == accumulator.text || (choiceOf? file type name.text).isSome
    | .tag tag fields =>
      (RelationalGuards.fieldSite plan.choiceField fields (file.choicePartTypes type tag.text)).any fun
        | (.path name parts, ty) =>
          (!parts.isEmpty || (choiceOf? file ty name.text).isNone) &&
          ((name.text == item.text && parts.map Name.text == plan.rowParts.map Name.text) ||
            (name.text == accumulator.text && parts.map Name.text == [plan.choiceField.text]))
        | _ => false
    | .ifValue _ _ _ _ yes no _ =>
      (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty &&
        turn file plan item accumulator type fuel yes.result &&
        turn file plan item accumulator type fuel no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm =>
        (arm.steps.getD []).isEmpty && turn file plan item accumulator type fuel arm.result
    | _ => false

private theorem turn_sound {file : File} {plan : ProjectionPlan} {item accumulator : Name} {type : String}
    {rows : List Result} {row state : Result} (member : row ∈ rows)
    (earlier : origin plan rows state) :
    ∀ fuel {env value result}, env.lookup item.text = some row →
      env.lookup accumulator.text = some state →
      turn file plan item accumulator type fuel value = true →
      SourceEvaluates file true env value type result → origin plan rows result := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ checked; contradiction
  | succ fuel ih =>
    intro env value result rowBound stateBound checked run
    simp only [turn] at checked
    split at checked
    next name =>
      simp only [Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at checked
      cases run with
      | tagAlone => simp [origin, Result.project, List.lookup]
      | param bare found projected _ =>
        rcases checked with named | ⟨tag, choice⟩
        · rw [named, stateBound] at found
          cases found
          rw [Result.project, Option.some.injEq] at projected
          simpa [projected] using earlier
        · rw [bare rfl] at choice
          contradiction
      | value bare missing _ _ _ _ =>
        rcases checked with named | ⟨tag, choice⟩
        · rw [named, stateBound] at missing
          contradiction
        · rw [bare rfl] at choice
          contradiction
    next tag fields =>
      obtain ⟨⟨written, ty⟩, found, certificate⟩ := (Option.any_eq_true ..).mp checked
      split at certificate
      next _ _ _ shape =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj shape
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at certificate
        obtain ⟨plain, certificate⟩ := certificate
        cases run with
        | tag evaluated =>
          obtain ⟨key, read, payload⟩ := RelationalGuards.fieldSite_sound evaluated found
          intro actual projected
          simp [Result.project, read] at projected
          subst actual
          cases payload with
          | tagAlone found => simp [found] at plain
          | param _ named projected _ =>
            rcases certificate with ⟨nameEq, fieldEq⟩ | ⟨nameEq, fieldEq⟩
            · rw [nameEq, rowBound] at named
              cases named
              rw [projectNames (b := plan.rowParts) (by simp [fieldEq])] at projected
              exact ⟨row, member, projected⟩
            · rw [nameEq, stateBound] at named
              cases named
              rw [projectNames (b := [plan.choiceField]) (by simp [fieldEq])] at projected
              exact earlier key projected
          | value _ missing _ _ _ _ =>
            rcases certificate with ⟨nameEq, _⟩ | ⟨nameEq, _⟩
            · rw [nameEq, rowBound] at missing
              contradiction
            · rw [nameEq, stateBound] at missing
              contradiction
      next => contradiction
    next op left right operand yes no pos =>
      simp only [Bool.and_eq_true, and_assoc, List.isEmpty_iff] at checked
      obtain ⟨yesSteps, noSteps, yesTurn, noTurn⟩ := checked
      cases run with
      | ifValue _ _ _ selected =>
        split at selected
        · change SourceEvaluatesBody file true env (yes.steps.getD []) yes.result type result at selected
          rw [yesSteps] at selected
          cases selected with
          | ret evaluated => exact ih rowBound stateBound yesTurn evaluated
        · change SourceEvaluatesBody file true env (no.steps.getD []) no.result type result at selected
          rw [noSteps] at selected
          cases selected with
          | ret evaluated => exact ih rowBound stateBound noTurn evaluated
    next subject arms pos =>
      have proveArm {arm : MatchArm Value} (member : arm ∈ arms)
          (branch : SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type result) :
          origin plan rows result := by
        have valid := List.all_eq_true.mp checked arm member
        simp only [Bool.and_eq_true, List.isEmpty_iff] at valid
        rw [valid.1] at branch
        cases branch with
        | ret evaluated => exact ih rowBound stateBound valid.2 evaluated
      cases run with
      | matchLocal _ _ arm branch => exact proveArm (List.mem_of_find?_eq_some arm) branch
      | matchGlobal _ _ _ _ arm branch => exact proveArm (List.mem_of_find?_eq_some arm) branch
    next => contradiction

private theorem fold_sound {file : File} {plan : ProjectionPlan} {item accumulator : Name}
    {body : ConditionalBranch Value} {env : List (String × Result)} {type : String}
    {rows : List Result} (apart : item.text ≠ accumulator.text) (steps : body.steps.getD [] = [])
    (checked : turn file plan item accumulator type 64 body.result = true) :
    ∀ {remaining state result}, (∀ row ∈ remaining, row ∈ rows) → origin plan rows state →
      SourceEvaluatesFor file true env item.text accumulator.text body type (.items remaining) state result →
      origin plan rows result := by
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
        have next := turn_sound (members row (by simp)) prior 64
          (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart]) (by simp) checked evaluated
        exact ih (fun r hr => members r (List.mem_cons_of_mem _ hr)) next rest

def checksProjection (file : File) (fn : FnDecl) (plan : ProjectionPlan) : Bool :=
  match fn.steps, fn.returnValue with
  | [], .forValue item (.path input []) collectionType accumulator (.path initial []) body _ =>
    input.text == plan.input.text && (choiceOf? file collectionType input.text).isNone &&
      (choiceOf? file fn.result.text initial.text).isSome && item.text != accumulator.text &&
      (body.steps.getD []).isEmpty && turn file plan item accumulator fn.result.text 64 body.result
  | _, _ => false

/-- The selected payload comes from a single row of the original input list.
An empty row projection certifies the full row. -/
theorem checksProjection_sound {file : File} {fn : FnDecl} {plan : ProjectionPlan} {env : List (String × Result)}
    {rows : List Result} {result key : Result}
    (checked : checksProjection file fn plan = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (run : SourceEvaluatesBody file true env fn.steps fn.returnValue fn.result.text result)
    (selected : result.project [plan.choiceField] = some key) :
    ∃ row ∈ rows, row.project plan.rowParts = some key := by
  unfold checksProjection at checked
  split at checked
  next item collection collectionType accumulator seed body pos steps returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, List.isEmpty_iff,
      Option.isNone_iff_eq_none, Option.isSome_iff_exists] at checked
    obtain ⟨named, plain, ⟨tag, tagFound⟩, apart, bodySteps, validTurn⟩ := checked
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
        have empty {state} (seedRun : SourceEvaluates file true env (.path seed []) fn.result.text state) :
            origin plan rows state := by
          cases seedRun with
          | tagAlone => simp [origin, Result.project, List.lookup]
          | param bare => rw [bare rfl] at tagFound; contradiction
          | value bare => rw [bare rfl] at tagFound; contradiction
        exact fold_sound apart bodySteps validTurn (fun _ h => h) (empty seedRun) folded key selected
  next => contradiction

def checks (file : File) (fn : FnDecl) (plan : Plan) : Bool :=
  checksProjection file fn ⟨plan.input, [plan.rowKey], plan.choiceKey⟩

/-- The selected key, whenever present, belongs to a row from the input list. -/
theorem checks_sound {file : File} {fn : FnDecl} {plan : Plan} {env : List (String × Result)}
    {rows : List Result} {result key : Result}
    (checked : checks file fn plan = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (run : SourceEvaluatesBody file true env fn.steps fn.returnValue fn.result.text result)
    (selected : result.project [plan.choiceKey] = some key) :
    ∃ row ∈ rows, row.project [plan.rowKey] = some key :=
  checksProjection_sound (plan := ⟨plan.input, [plan.rowKey], plan.choiceKey⟩) checked input run selected

/-- On an empty input the selector returns its initial missing choice. -/
def startsMissing (file : File) (fn : FnDecl) (input missing : Name) : Bool :=
  match fn.steps, fn.returnValue with
  | [], .forValue _ (.path collection []) ty _ (.path seed []) _ _ =>
    collection.text == input.text && (choiceOf? file ty collection.text).isNone &&
      seed.text == missing.text && (choiceOf? file fn.result.text seed.text).isSome
  | _, _ => false

theorem startsMissing_sound {file : File} {fn : FnDecl} {input missing : Name} {env : List (String × Result)}
    {result : Result} (checked : startsMissing file fn input missing = true)
    (bound : env.lookup input.text = some (.list []))
    (run : SourceEvaluatesBody file true env fn.steps fn.returnValue fn.result.text result) :
    result = .tag missing.text [] := by
  unfold startsMissing at checked
  split at checked
  next item collection ty accumulator seed body pos steps returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at checked
    obtain ⟨sameInput, plain, sameTag, ⟨_, tag⟩⟩ := checked
    rw [steps, returned] at run
    cases run with
    | ret evaluated =>
      cases evaluated with
      | forValue _ collectionRun cursor seedRun folded =>
        have found := RelationalGuards.read_bound_path plain (sameInput.symm ▸ bound) collectionRun
        simp only [Result.project, Option.some.injEq] at found
        subst_vars
        simp only [ForCursor.ofResult, Option.some.injEq] at cursor
        subst_vars
        cases folded with
        | done =>
          cases seedRun with
          | tagAlone => rw [sameTag]
          | param noTag => rw [noTag rfl] at tag; contradiction
          | value noTag => rw [noTag rfl] at tag; contradiction
        | next advanced => simp [ForCursor.advance] at advanced
  next => contradiction

end Buttermilk.Verification.ChoiceKeyOrigin
