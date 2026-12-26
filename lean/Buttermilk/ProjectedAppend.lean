import Buttermilk.ProjectedValue
import Buttermilk.CompatibilityScan

/-! Certify the exact payload of an append within a returned record. -/

namespace Buttermilk.Verification.ProjectedAppend

open RelationalGuards (Path pathOf read_evaluated_path)
open ProjectedValue (site)

def checks (file : File) (type : String) (value : Value) (parts : List Name) (input payload : Path) : Bool :=
  (site file parts type value).any fun target =>
    target.remaining.isEmpty &&
    match target.value with
    | .listAppend source (.path root suffix) _ receiver =>
      decide (pathOf source = some input) && decide (pathOf (.path root suffix) = some payload) &&
        (file.listItem? receiver).any (fun item => (choiceOf? file item root.text).isNone)
    | _ => false

theorem checks_sound {file : File} {type : String} {value : Value} {parts : List Name} {input payload : Path}
    {env : List (String × Result)} {rows : List Result} {row result : Result}
    (checked : checks file type value parts input payload = true)
    (prior : input.read env = some (.list rows)) (selected : payload.read env = some row)
    (run : SourceEvaluates file true env value type result) :
    result.project parts = some (.list (appendItem rows row)) := by
  obtain ⟨target, found, checked⟩ := (Option.any_eq_true ..).mp checked
  simp only [Bool.and_eq_true, List.isEmpty_iff] at checked
  obtain ⟨empty, append⟩ := checked
  obtain ⟨r, evaluated, projected⟩ := ProjectedValue.site_sound found run
  rw [empty, Result.project] at projected
  split at append
  next source root suffix method receiver expression =>
    rw [expression] at evaluated
    simp only [Bool.and_eq_true, decide_eq_true_eq, pathOf, Option.some.injEq] at append
    obtain ⟨⟨inputPath, payloadPath⟩, listed⟩ := append
    subst payload
    obtain ⟨item, itemType, plainRow⟩ := (Option.any_eq_true ..).mp listed
    have nonTag := Option.isNone_iff_eq_none.mp plainRow
    cases path : source <;> simp [path] at inputPath
    case path head names =>
      subst input
      rw [path] at evaluated
      cases evaluated with
      | listAppend declared old added _ =>
        rw [itemType] at declared
        cases declared
        have actualRows := read_evaluated_path (suffix := [])
          (CompatibilityScan.list_no_choice itemType _) (by simpa using prior) old
        have actualRow := read_evaluated_path (suffix := []) nonTag (by simpa using selected) added
        simp only [Result.project, Option.some.injEq, Result.list.injEq] at actualRows actualRow
        simpa [actualRows, actualRow] using projected
  next => contradiction

structure Decision where
  callee : String
  accepted : String

/-- The exact decision call accepts the proposed row for the given list. -/
def Decision.Accepts (decision : Decision) (file : File) (confirmed row : Result) : Prop :=
  ∃ fn fields, file.fnNamed? decision.callee = some fn ∧
    SourceEvaluatesBody file true (bindParams fn.params [confirmed, row])
      fn.steps fn.returnValue fn.result.text (.tag decision.accepted fields)

private def decisionFor (helper : FnDecl) : Option Decision := do
  let [.bind _ _ (.call decider _)] := helper.steps | none
  let .matchValue _ [] arms _ := helper.returnValue | none
  let arm ← arms.find? fun arm => match arm.result with | .listAppend .. => true | _ => false
  some ⟨decider.text, arm.tag.text⟩

/-- The helper tests the requested decision on its own list and row arguments
and returns the original row in the append branch. -/
private def conditionalHelper (file : File) (helper : FnDecl) (decision : Decision) : Bool :=
  match helper.params, helper.steps with
  | [list, row], [.bind bound _ (.call decider [.path first [], .path second []])] =>
    list.name.text != row.name.text && bound.text != row.name.text &&
    first.text == list.name.text && second.text == row.name.text && decider.text == decision.callee &&
    (file.fnNamed? decider.text).any (fun fn =>
      match fn.params with
      | [a, b] => (choiceOf? file a.type.text first.text).isNone && (choiceOf? file b.type.text second.text).isNone
      | _ => false) &&
    (choiceOf? file row.type.text row.name.text).isNone &&
    decide (file.listItem? helper.result.text = some row.type.text) &&
    (KeyedUniqueness.appendedRow helper.returnValue decision.accepted).any (fun v =>
      match v with
      | .path name [] => name.text == row.name.text
      | _ => false) &&
    KeyedUniqueness.selectsAppend file helper list.name.text decision.accepted
  | _, _ => false

private theorem conditionalHelper_sound {file : File} {helper : FnDecl} {decision : Decision}
    {confirmed : List Result} {row output : Result}
    (nsd : NoStoredDefinedOps file)
    (checked : conditionalHelper file helper decision = true)
    (permits : decision.Accepts file (.list confirmed) row)
    (run : SourceEvaluatesBody file true (bindParams helper.params [.list confirmed, row])
      helper.steps helper.returnValue helper.result.text output) :
    output = .list (appendItem confirmed row) := by
  unfold conditionalHelper at checked
  split at checked
  next list item bound boundType decider first second params steps =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Option.isNone_iff_eq_none] at checked
    obtain ⟨distinctArgs, boundRow, listName, rowName, decisionName, found, plainRow, listed, append, selects⟩ := checked
    obtain ⟨fn, named, plain⟩ := (Option.any_eq_true ..).mp found
    split at plain
    next left right fnParams =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
      have listedArgs : (bindParams helper.params [.list confirmed, row]).lookup list.name.text = some (.list confirmed) := by
        simp [params, bindParams]
      have rowArg : (bindParams helper.params [.list confirmed, row]).lookup item.name.text = some row := by
        simp [params, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm distinctArgs)]
      have required : ∀ {value type name tag fields},
          helper.steps = [.bind name type value] →
          SourceEvaluates file true (bindParams helper.params [.list confirmed, row]) value type.text (.tag tag fields) →
          tag = decision.accepted := by
        intro value type name tag fields wrote actual
        rw [steps] at wrote
        simp only [List.cons.injEq, StepOf.bind.injEq, and_true] at wrote
        obtain ⟨_, _, rfl⟩ := wrote
        obtain ⟨a, b, ta, tb, types, leftEval, rightEval, invoked⟩ := CompatibilityScan.callTwo named actual
        simp only [fnParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at types
        obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
        have leftValue := KeyedUniqueness.boundPath plain.1 (listName.symm ▸ listedArgs) leftEval
        have rightValue := KeyedUniqueness.boundPath plain.2 (rowName.symm ▸ rowArg) rightEval
        subst a b
        obtain ⟨accepted, _, acceptedNamed, acceptedRun⟩ := permits
        rw [decisionName, acceptedNamed] at named
        cases named
        exact (Result.tag.inj (body_deterministic nsd invoked acceptedRun)).1
      obtain ⟨_, _, decisionLocal, fields, rowValue, rowType, actualRow, actualSteps, _, wroteAppend,
        actualType, rowEval, appended⟩ := KeyedUniqueness.selectsAppend_of_required_tag selects listedArgs required run
      obtain ⟨written, found, wroteRow⟩ := (Option.any_eq_true ..).mp append
      rw [wroteAppend] at found
      cases found
      split at wroteRow
      next name =>
        have same := beq_iff_eq.mp wroteRow
        rw [steps] at actualSteps
        simp only [List.cons.injEq, StepOf.bind.injEq, and_true] at actualSteps
        obtain ⟨rfl, _, _⟩ := actualSteps
        have types := Option.some.inj (actualType.symm.trans listed)
        subst rowType
        have value := KeyedUniqueness.boundPath (same.symm ▸ plainRow) (value := row)
          (by simp [List.lookup_cons, same, beq_eq_false_iff_ne.mpr (Ne.symm boundRow), rowArg]) rowEval
        simpa [value] using appended
      next => contradiction
    next => contradiction
  next => contradiction

def readsCall (file : File) (fn : FnDecl) (first second : Name) : Bool :=
  match fn.params with
  | [a, b] => (choiceOf? file a.type.text first.text).isNone && (choiceOf? file b.type.text second.text).isNone
  | _ => false

private theorem conditionalCall_sound {file : File} {fn : FnDecl} {callee first second : Name}
    {firstParts secondParts : List Name} {type : String} {env : List (String × Result)}
    {decision : Decision} {confirmed : List Result} {row output : Result}
    (nsd : NoStoredDefinedOps file) (named : file.fnNamed? callee.text = some fn)
    (plain : readsCall file fn first second = true)
    (checked : conditionalHelper file fn decision = true)
    (before : (Path.mk first.text (firstParts.map Name.text)).read env = some (.list confirmed))
    (payload : (Path.mk second.text (secondParts.map Name.text)).read env = some row)
    (permits : decision.Accepts file (.list confirmed) row)
    (run : SourceEvaluates file true env (.call callee [.path first firstParts, .path second secondParts]) type output) :
    output = .list (appendItem confirmed row) := by
  obtain ⟨a, b, _, _, types, left, right, invoked⟩ := CompatibilityScan.callTwo named run
  unfold readsCall at plain
  split at plain
  next p q params =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    simp only [params, List.map_cons, List.map_nil, List.cons.injEq, and_true] at types
    obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
    have readLeft := read_evaluated_path (suffix := []) plain.1 (by simpa using before) left
    have readRight := read_evaluated_path (suffix := []) plain.2 (by simpa using payload) right
    simp only [Result.project, Option.some.injEq] at readLeft readRight
    subst a b
    exact conditionalHelper_sound nsd checked permits invoked
  next => contradiction

private def Conditional.Sound (file : File) (type : String) (value : Value) (parts : List Name)
    (input payload : Path) (decision : Decision) : Prop :=
  ∀ (env : List (String × Result)) (rows : List Result) (row result : Result),
    NoStoredDefinedOps file →
    input.read env = some (.list rows) → payload.read env = some row →
    decision.Accepts file (.list rows) row →
    SourceEvaluates file true env value type result →
    result.project parts = some (.list (appendItem rows row))

/-- Read the exact decision required by a conditional append at the projected field. -/
private def conditional (file : File) (type : String) (value : Value) (parts : List Name) (input payload : Path) :
    Option { decision : Decision // Conditional.Sound file type value parts input payload decision } := do
  let target ← (site file parts type value).attach
  if empty : target.val.remaining = [] then
    match expression : target.val.value with
    | .call callee [.path first firstParts, .path second secondParts] =>
      let found ← (file.fnNamed? callee.text).attach
      let decision ← decisionFor found.val
      if details : Path.mk first.text (firstParts.map Name.text) = input ∧
          Path.mk second.text (secondParts.map Name.text) = payload ∧
          readsCall file found.val first second = true ∧ conditionalHelper file found.val decision = true then
        some ⟨decision, fun env rows row result nsd before selected permits run => by
          obtain ⟨projected, evaluated, resultField⟩ := ProjectedValue.site_sound target.property run
          rw [expression] at evaluated
          have appended := conditionalCall_sound nsd found.property details.2.2.1 details.2.2.2
            (details.1.symm ▸ before) (details.2.1.symm ▸ selected) permits evaluated
          simpa [empty, Result.project, appended] using resultField⟩
      else none
    | _ => none
  else none

private def BodySound (file : File) (type : String) (steps : List Step) (value : Value)
    (parts : List Name) (input payload : Path) (decision : Decision) : Prop :=
  ∀ (env : List (String × Result)) (rows : List Result) (row result : Result),
    NoStoredDefinedOps file →
    input.read env = some (.list rows) → payload.read env = some row →
    decision.Accepts file (.list rows) row →
    SourceEvaluatesBody file true env steps value type result →
    result.project parts = some (.list (appendItem rows row))

/-- Follow immutable bindings when the projected field returns a local holding
the append result. The two input paths must survive every prefix binding. -/
def conditionalBody (file : File) (type : String) (value : Value) (parts : List Name)
    (input payload : Path) :
    (steps : List Step) → Option { decision : Decision // BodySound file type steps value parts input payload decision }
  | [] =>
    (conditional file type value parts input payload).map fun accepted =>
      ⟨accepted.val, fun env rows row result nsd before selected permits run => by
        cases run with
        | ret evaluated => exact accepted.property env rows row result nsd before selected permits evaluated⟩
  | .bind localName localType expr :: rest =>
    if stable : input.root ≠ localName.text ∧ payload.root ≠ localName.text then
      let later := (conditionalBody file type value parts input payload rest).map fun accepted =>
        ⟨accepted.val, fun env rows row result nsd before selected permits run => by
          cases run with
          | bind bound returned =>
            exact accepted.property _ rows row result nsd
              (by simpa [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr stable.1] using before)
              (by simpa [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr stable.2] using selected)
              permits returned⟩
      match later with
      | some accepted => some accepted
      | none =>
        if copied : rest = [] ∧ ProjectedValue.copiedPath file type value parts = some ⟨localName.text, []⟩ then
          (conditional file localType.text expr [] input payload).map fun accepted =>
            ⟨accepted.val, fun env rows row result nsd before selected permits run => by
              rw [copied.1] at run
              cases run with
              | bind computed finished =>
                have appended := accepted.property env rows row _ nsd before selected permits computed
                cases finished with
                | ret returned =>
                  have same := ProjectedValue.copiedPath_sound copied.2 (by simp) returned
                  simp only [Path.read, List.lookup_cons, beq_self_eq_true, Option.bind_some,
                    Path.names, List.map_nil] at same
                  exact same.trans appended⟩
        else none
    else none
  | _ => none

end Buttermilk.Verification.ProjectedAppend
