import Buttermilk.ProjectedAppend

/-! A choice fold can certify the origin and eligibility of its returned payload. -/

namespace Buttermilk.Verification.ChoiceKeyOrigin

structure Plan where
  input : Name
  rowKey : Name
  choiceKey : Name

structure ProjectionPlan where
  input : Name
  rowParts : List Name
  choiceField : Name

open Verification.ProjectedAppend (Decision readsCall)

structure Guard where
  input : String
  decision : Decision

def Guard.Holds (guard : Guard) (file : File) (env : List (String × Result)) (row : Result) : Prop :=
  ∃ before, env.lookup guard.input = some before ∧ guard.decision.Accepts file before row

private def Eligible (guard : Option Guard) (file : File) (env : List (String × Result)) (row : Result) : Prop :=
  ∀ spec, guard = some spec → spec.Holds file env row

private def checksGuard (file : File) (guard : Option Guard) (item : Name)
    (op : Op) (type : String) (left right : Value) : Bool :=
  match guard, left, right with
  | some spec, .call callee [.path before [], .path proposed []], .path tag [] =>
    op == .equal && callee.text == spec.decision.callee && before.text == spec.input &&
    proposed.text == item.text && tag.text == spec.decision.accepted &&
    (choiceOf? file type tag.text).isSome &&
    (file.fnNamed? callee.text).any (fun fn => readsCall file fn before proposed)
  | _, _, _ => false

private theorem checksGuard_sound {file : File} {guard : Option Guard} {item : Name}
    {op : Op} {type : String} {left right : Value} {base env : List (String × Result)} {row a b : Result}
    (rowBound : env.lookup item.text = some row)
    (stable : ∀ spec, guard = some spec → env.lookup spec.input = base.lookup spec.input)
    (boundInput : ∀ spec, guard = some spec → (base.lookup spec.input).isSome = true)
    (checked : checksGuard file guard item op type left right = true)
    (leftRun : SourceEvaluates file true env left type a)
    (rightRun : SourceEvaluates file true env right type b)
    (passed : op.test a b = true) :
    Eligible guard file base row := by
  intro spec selected
  rw [selected] at checked
  unfold checksGuard at checked
  split at checked
  next _ _ checkedGuard callee before proposed tag same =>
    cases Option.some.inj same
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, Option.isSome_iff_exists] at checked
    obtain ⟨opKind, name, beforeName, rowName, yesName, ⟨_, declared⟩, known⟩ := checked
    have acceptedTag : b = .tag spec.decision.accepted [] := by
      cases rightRun with
      | tagAlone => simp [yesName]
      | param plain => rw [plain rfl] at declared; contradiction
      | value plain => rw [plain rfl] at declared; contradiction
    rw [opKind, acceptedTag] at passed
    cases a <;> simp [Op.test] at passed
    case tag actual fields =>
      subst actual
      obtain ⟨fn, named, plain⟩ := (Option.any_eq_true ..).mp known
      obtain ⟨old, picked, _, _, types, listRun, proposedRun, executed⟩ := CompatibilityScan.callTwo named leftRun
      unfold readsCall at plain
      split at plain
      next pa pb args =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
        simp only [args, List.map_cons, List.map_nil, List.cons.injEq, and_true] at types
        obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
        have prior : env.lookup before.text = some old := by
          cases listRun with
          | tagAlone inconsistent => rw [plain.1] at inconsistent; contradiction
          | param _ bound value _ => simp [Result.project] at value; simpa [value] using bound
          | value _ missing _ _ _ _ =>
            have available := boundInput spec selected
            rw [beforeName, stable spec selected] at missing
            simp [missing] at available
        have sameRow := KeyedUniqueness.boundPath plain.2 (rowName.symm ▸ rowBound) proposedRun
        subst picked
        have priorAtBase := (stable spec selected).symm.trans (beforeName ▸ prior)
        exact ⟨old, priorAtBase, fn, fields, name ▸ named, executed⟩
      next => contradiction
  next => contradiction

private def isZero : Value → Bool
  | .number text _ => text.toSlice.toInt? == some 0
  | _ => false

private theorem isZero_sound {file : File} {env : List (String × Result)} {type : String}
    {value : Value} {result : Result}
    (checked : isZero value = true) (run : SourceEvaluates file true env value type result) :
    result = .number 0 := by
  unfold isZero at checked
  split at checked
  next text _ =>
    cases run
    simp [String.toInt!, String.Slice.toInt!, beq_iff_eq.mp checked]
  next => contradiction

-- The reader encodes a conjunction as a short-circuiting numeric condition.
-- A positive value must come from the taken arm when the other arm is zero.
private def positiveChecks (file : File) (guard : Option Guard) (item : Name) : Nat → Value → Bool
  | 0, _ => false
  | fuel + 1, value =>
    match value with
    | .ifValue op left right operand yes no _ =>
      (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty && isZero no.result &&
        (checksGuard file guard item op.op operand left right || positiveChecks file guard item fuel yes.result)
    | _ => false

private theorem positiveChecks_sound {file : File} {guard : Option Guard} {item : Name}
    {base env : List (String × Result)} {row : Result}
    (rowBound : env.lookup item.text = some row)
    (stable : ∀ spec, guard = some spec → env.lookup spec.input = base.lookup spec.input)
    (boundInput : ∀ spec, guard = some spec → (base.lookup spec.input).isSome = true) :
    ∀ fuel {value type result}, positiveChecks file guard item fuel value = true →
      SourceEvaluates file true env value type result →
      (∃ number, result = .number number ∧ 0 < number) → Eligible guard file base row := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ checked; contradiction
  | succ fuel ih =>
    intro value type result checked run positive
    simp only [positiveChecks] at checked
    split at checked
    next op left right operand yes no pos =>
      simp only [Bool.and_eq_true, and_assoc, List.isEmpty_iff, Bool.or_eq_true] at checked
      obtain ⟨yesEmpty, noEmpty, zero, accepted⟩ := checked
      cases run with
      | ifValue _ leftEval rightEval chosen =>
        split at chosen
        · rename_i passed
          change SourceEvaluatesBody file true env (yes.steps.getD []) yes.result type result at chosen
          rw [yesEmpty] at chosen
          cases chosen with
          | ret evaluated =>
            rcases accepted with test | branch
            · exact checksGuard_sound rowBound stable boundInput test leftEval rightEval passed
            · exact ih branch evaluated positive
        · change SourceEvaluatesBody file true env (no.steps.getD []) no.result type result at chosen
          rw [noEmpty] at chosen
          cases chosen with
          | ret evaluated =>
            obtain ⟨number, found, nonzero⟩ := positive
            rw [isZero_sound zero evaluated] at found
            cases found
            exact (Int.lt_irrefl _ nonzero).elim
    next => contradiction

private def provesGuard (file : File) (guard : Option Guard) (item : Name)
    (op : Op) (type : String) (left right : Value) : Bool :=
  checksGuard file guard item op type left right ||
    (op == .greater && isZero right && positiveChecks file guard item 64 left)

private theorem provesGuard_sound {file : File} {guard : Option Guard} {item : Name}
    {op : Op} {type : String} {left right : Value} {base env : List (String × Result)} {row a b : Result}
    (rowBound : env.lookup item.text = some row)
    (stable : ∀ spec, guard = some spec → env.lookup spec.input = base.lookup spec.input)
    (boundInput : ∀ spec, guard = some spec → (base.lookup spec.input).isSome = true)
    (checked : provesGuard file guard item op type left right = true)
    (leftRun : SourceEvaluates file true env left type a)
    (rightRun : SourceEvaluates file true env right type b)
    (passed : op.test a b = true) :
    Eligible guard file base row := by
  simp only [provesGuard, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at checked
  rcases checked with direct | ⟨⟨greater, zero⟩, encoded⟩
  · exact checksGuard_sound rowBound stable boundInput direct leftRun rightRun passed
  · have positive : ∃ n, a = .number n ∧ 0 < n := by
      rw [greater, isZero_sound zero rightRun] at passed
      cases a <;> simp [Op.test] at passed
      case number n => exact ⟨n, rfl, passed⟩
    exact positiveChecks_sound rowBound stable boundInput 64 encoded leftRun positive

private def origin (plan : ProjectionPlan) (guard : Option Guard) (file : File) (base : List (String × Result)) (rows : List Result) (result : Result) : Prop :=
  ∀ key, result.project [plan.choiceField] = some key →
    ∃ row ∈ rows, row.project plan.rowParts = some key ∧ Eligible guard file base row

private def turn (file : File) (plan : ProjectionPlan) (guard : Option Guard)
    (item accumulator : Name) (type : String) :
    Nat → Bool → Value → Bool
  | 0, _, _ => false
  | fuel + 1, known, value =>
    match value with
    | .path name [] =>
      name.text == accumulator.text || (choiceOf? file type name.text).isSome
    | .tag tag fields =>
      (RelationalGuards.fieldSite plan.choiceField fields (file.choicePartTypes type tag.text)).any fun
        | (.path name parts, ty) =>
          (!parts.isEmpty || (choiceOf? file ty name.text).isNone) &&
          ((name.text == item.text && parts.map Name.text == plan.rowParts.map Name.text && (guard.isNone || known)) ||
            (name.text == accumulator.text && parts.map Name.text == [plan.choiceField.text]))
        | _ => false
    | .ifValue op left right operand yes no _ =>
      (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty &&
        turn file plan guard item accumulator type fuel (known || (guard.isSome && provesGuard file guard item op.op operand left right)) yes.result &&
        turn file plan guard item accumulator type fuel known no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm =>
        (arm.steps.getD []).isEmpty && turn file plan guard item accumulator type fuel known arm.result
    | _ => false

private theorem turn_sound {file : File} {plan : ProjectionPlan} {item accumulator : Name} {type : String}
    {rows : List Result} {row state : Result} {guard : Option Guard} {base : List (String × Result)}
    (member : row ∈ rows)
    (earlier : origin plan guard file base rows state)
    (boundInput : ∀ spec, guard = some spec → (base.lookup spec.input).isSome = true) :
    ∀ fuel {env value result known}, env.lookup item.text = some row →
      env.lookup accumulator.text = some state →
      (∀ spec, guard = some spec → env.lookup spec.input = base.lookup spec.input) →
      (known = true → Eligible guard file base row) →
      turn file plan guard item accumulator type fuel known value = true →
      SourceEvaluates file true env value type result → origin plan guard file base rows result := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ checked; contradiction
  | succ fuel ih =>
    intro env value result known rowBound stateBound stable eligible checked run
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
            rcases certificate with ⟨⟨nameEq, fieldEq⟩, available⟩ | ⟨nameEq, fieldEq⟩
            · rw [nameEq, rowBound] at named
              cases named
              rw [projectNames (b := plan.rowParts) (by simp [fieldEq])] at projected
              refine ⟨row, member, projected, ?_⟩
              rcases available with unguarded | known
              · intro spec bound
                simp [bound] at unguarded
              · exact eligible known
            · rw [nameEq, stateBound] at named
              cases named
              rw [projectNames (b := [plan.choiceField]) (by simp [fieldEq])] at projected
              exact earlier key projected
          | value _ missing _ _ _ _ =>
            rcases certificate with ⟨⟨nameEq, _⟩, _⟩ | ⟨nameEq, _⟩
            · rw [nameEq, rowBound] at missing
              contradiction
            · rw [nameEq, stateBound] at missing
              contradiction
      next => contradiction
    next op left right operand yes no pos =>
      simp only [Bool.and_eq_true, and_assoc, List.isEmpty_iff] at checked
      obtain ⟨yesSteps, noSteps, yesTurn, noTurn⟩ := checked
      cases run with
      | ifValue _ leftEval rightEval selected =>
        split at selected
        · rename_i passed
          change SourceEvaluatesBody file true env (yes.steps.getD []) yes.result type result at selected
          rw [yesSteps] at selected
          cases selected with
          | ret evaluated =>
            refine ih rowBound stateBound stable (fun success => ?_) yesTurn evaluated
            simp only [Bool.or_eq_true] at success
            rcases success with known | checked
            · exact eligible known
            · simp only [Bool.and_eq_true] at checked
              exact provesGuard_sound rowBound stable boundInput checked.2 leftEval rightEval passed
        · change SourceEvaluatesBody file true env (no.steps.getD []) no.result type result at selected
          rw [noSteps] at selected
          cases selected with
          | ret evaluated => exact ih rowBound stateBound stable eligible noTurn evaluated
    next subject arms pos =>
      have proveArm {arm : MatchArm Value} (member : arm ∈ arms)
          (branch : SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type result) :
          origin plan guard file base rows result := by
        have valid := List.all_eq_true.mp checked arm member
        simp only [Bool.and_eq_true, List.isEmpty_iff] at valid
        rw [valid.1] at branch
        cases branch with
        | ret evaluated => exact ih rowBound stateBound stable eligible valid.2 evaluated
      cases run with
      | matchLocal _ _ arm branch => exact proveArm (List.mem_of_find?_eq_some arm) branch
      | matchGlobal _ _ _ _ arm branch => exact proveArm (List.mem_of_find?_eq_some arm) branch
    next => contradiction

private theorem fold_sound {file : File} {plan : ProjectionPlan} {item accumulator : Name}
    {body : ConditionalBranch Value} {env : List (String × Result)} {type : String}
    {rows : List Result} {guard : Option Guard} (apart : item.text ≠ accumulator.text) (steps : body.steps.getD [] = [])
    (fresh : ∀ spec, guard = some spec → spec.input ≠ item.text ∧ spec.input ≠ accumulator.text)
    (boundInput : ∀ spec, guard = some spec → (env.lookup spec.input).isSome = true)
    (checked : turn file plan guard item accumulator type 64 false body.result = true) :
    ∀ {remaining state result}, (∀ row ∈ remaining, row ∈ rows) → origin plan guard file env rows state →
      SourceEvaluatesFor file true env item.text accumulator.text body type (.items remaining) state result →
      origin plan guard file env rows result := by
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
        have next := turn_sound (members row (by simp)) prior boundInput 64
          (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart]) (by simp)
          (fun spec selected => by
            obtain ⟨itemFresh, accFresh⟩ := fresh spec selected
            simp [List.lookup_cons, beq_eq_false_iff_ne.mpr itemFresh, beq_eq_false_iff_ne.mpr accFresh])
          (by simp) checked evaluated
        exact ih (fun r hr => members r (List.mem_cons_of_mem _ hr)) next rest

def checksEligibleProjection (file : File) (fn : FnDecl) (plan : ProjectionPlan) (guard : Option Guard) : Bool :=
  match fn.steps, fn.returnValue with
  | [], .forValue item (.path input []) collectionType accumulator (.path initial []) body _ =>
    input.text == plan.input.text && (choiceOf? file collectionType input.text).isNone &&
      (choiceOf? file fn.result.text initial.text).isSome && item.text != accumulator.text &&
      (guard.all fun spec => spec.input != item.text && spec.input != accumulator.text) &&
      (body.steps.getD []).isEmpty && turn file plan guard item accumulator fn.result.text 64 false body.result
  | _, _ => false

/-- The projected payload comes from a single row that passed the guard, when
a guard was required. An empty row projection certifies the full row. -/
theorem checksEligibleProjection_sound {file : File} {fn : FnDecl} {plan : ProjectionPlan}
    {env : List (String × Result)} {guard : Option Guard} {rows : List Result} {result key : Result}
    (checked : checksEligibleProjection file fn plan guard = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (guardBound : ∀ spec, guard = some spec → (env.lookup spec.input).isSome = true)
    (run : SourceEvaluatesBody file true env fn.steps fn.returnValue fn.result.text result)
    (selected : result.project [plan.choiceField] = some key) :
    ∃ row ∈ rows, row.project plan.rowParts = some key ∧
      ∀ spec, guard = some spec → spec.Holds file env row := by
  unfold checksEligibleProjection at checked
  split at checked
  next item collection collectionType accumulator seed body pos steps returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, List.isEmpty_iff,
      Option.isNone_iff_eq_none, Option.isSome_iff_exists] at checked
    obtain ⟨named, plain, ⟨tag, tagFound⟩, apart, fresh, bodySteps, validTurn⟩ := checked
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
            origin plan guard file env rows state := by
          cases seedRun with
          | tagAlone => simp [origin, Result.project, List.lookup]
          | param bare => rw [bare rfl] at tagFound; contradiction
          | value bare => rw [bare rfl] at tagFound; contradiction
        have distinct : ∀ spec, guard = some spec → spec.input ≠ item.text ∧ spec.input ≠ accumulator.text := by
          intro spec selected
          simpa [selected] using fresh
        exact fold_sound apart bodySteps distinct guardBound validTurn (fun _ h => h) (empty seedRun) folded key selected
  next => contradiction

def checksProjection (file : File) (fn : FnDecl) (plan : ProjectionPlan) : Bool :=
  checksEligibleProjection file fn plan none

theorem checksProjection_sound {file : File} {fn : FnDecl} {plan : ProjectionPlan} {env : List (String × Result)}
    {rows : List Result} {result key : Result}
    (checked : checksProjection file fn plan = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (run : SourceEvaluatesBody file true env fn.steps fn.returnValue fn.result.text result)
    (selected : result.project [plan.choiceField] = some key) :
    ∃ row ∈ rows, row.project plan.rowParts = some key := by
  obtain ⟨row, member, agrees, _⟩ := checksEligibleProjection_sound (guard := none) checked input (by simp) run selected
  exact ⟨row, member, agrees⟩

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
