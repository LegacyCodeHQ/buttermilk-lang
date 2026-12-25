import Buttermilk.ChoiceKeyOrigin
import Buttermilk.KeyedErasure
import Buttermilk.FoldExhaustion
import Buttermilk.ClaimValue
import Buttermilk.Determinism
import Buttermilk.CompatibilityScan

/-! A list-driven fold cannot leave a selectable row when its turns either
keep a list whose selector missed, or erase a key witnessed in that list. -/

namespace Buttermilk.Verification.RankedListDrain

abbrev Env := List (String × Result)

private def Stops (file : File) (selector missed : String) (state : Result) : Prop :=
  ∀ f choice, file.fnNamed? selector = some f →
    SourceEvaluatesBody file true (bindParams f.params [state]) f.steps f.returnValue f.result.text choice →
    ∃ fields, choice = .tag missed fields

private def erasedField (fn : FnDecl) : Option Name :=
  match fn.returnValue with
  | .forValue _ _ _ _ _ body _ =>
    match body.result with
    | .ifValue _ (.path _ [field]) _ _ _ _ _ => some field
    | _ => none
  | _ => none

private def pairChecks (file : File) (selector erase : FnDecl) (type : String) (missed key : Name) : Bool :=
  match selector.params, erase.params, erasedField erase with
  | [input], [queue, needle], some field =>
    input.type.text == type && queue.type.text == type && erase.result.text == type &&
      queue.name.text != needle.name.text && intBacked file needle.type.text &&
      ChoiceKeyOrigin.startsMissing file selector input.name missed &&
      ChoiceKeyOrigin.checks file selector ⟨input.name, field, key⟩ &&
      KeyedErasure.checks file erase ⟨queue.name, needle.name, field⟩
  | _, _, _ => false

private def turnChecks (file : File) (selector missed accumulator : Name) (type : String)
    (body : ConditionalBranch Value) : Bool :=
  match body.steps.getD [], body.result with
  | [.bind chosen _ (.call select [.path input []])], .matchValue subject [] [skip, hit] _ =>
    match skip.result, hit.result with
    | .path unchanged [], .call erase [.path current [], .path selection [key]] =>
      select.text == selector.text && input.text == accumulator.text &&
      subject.text == chosen.text && chosen.text != accumulator.text &&
      skip.tag.text == missed.text && hit.tag.text != missed.text &&
      unchanged.text == accumulator.text && (choiceOf? file type unchanged.text).isNone &&
      current.text == accumulator.text && selection.text == chosen.text &&
      (skip.steps.getD []).isEmpty && (hit.steps.getD []).isEmpty &&
      (file.fnNamed? selector.text).any (fun picker =>
        (file.fnNamed? erase.text).any (fun eraser => pairChecks file picker eraser type missed key))
    | _, _ => false
  | _, _ => false

private def checks (file : File) (fn : FnDecl) (selector missed : Name) : Bool :=
  match fn.params, fn.steps, fn.returnValue with
  | [param], [], .forValue item (.path collection []) ty accumulator (.path seed []) body _ =>
    ty == fn.result.text && ty == param.type.text && (file.listItem? ty).isSome &&
      collection.text == param.name.text && seed.text == param.name.text &&
      (choiceOf? file ty collection.text).isNone && (choiceOf? file ty seed.text).isNone &&
      item.text != accumulator.text &&
      param.name.text != missed.text && missed.text != "result" &&
      turnChecks file selector missed accumulator ty body
  | _, _, _ => false

def proves (file : File) (fn : FnDecl) (claim : Claim) : Bool :=
  match claim.given, claim.each, claim.holds with
  | none, none, .compare (.call selector [.path result []]) .eq (.path missed []) =>
    result.text == "result" && checks file fn selector missed
  | _, _, _ => false

/-- The postcondition's bounded selector call answers. -/
def Answers (file : File) (fn : FnDecl) (claim : Claim) (args : List Result) (result : Result) : Prop :=
  proves file fn claim = true →
    (conditionValue file (("result", result) :: bindParams fn.params args) claim.holds).isSome = true

private theorem intAdmission {file : File} {type : String} {r : Result}
    (integer : intBacked file type = true) (admitted : admitsResult file type r = true) :
    ∃ n, r = .number n := by
  unfold intBacked at integer
  split at integer
  next name rep limits named =>
    simp only [Bool.or_eq_true, beq_iff_eq] at integer
    cases r <;> simp_all [admitsResult]
  next => contradiction

private theorem singleArgument {file : File} {env : Env} {types : List String}
    {head : Name} {value : Result} {args : List Result}
    (bound : env.lookup head.text = some value) (plain : ∀ ty ∈ types, choiceOf? file ty head.text = none)
    (run : SourceEvaluatesArgs file true env [.path head []] types args) :
    args = [value] := by
  cases run with
  | cons first rest =>
    cases rest
    have read := RelationalGuards.read_bound_path (plain _ (by simp)) bound first
    simpa [Result.project, Option.some.injEq] using read.symm

private theorem projectedInteger {file : File} {env : Env} {root field : Name} {type : String}
    {base value : Result} (integer : intBacked file type = true)
    (bound : env.lookup root.text = some base)
    (run : SourceEvaluates file true env (.path root [field]) type value) :
    ∃ n, value = .number n ∧ base.project [field] = some (.number n) := by
  cases run with
  | param _ lookup projected admitted =>
    rw [bound] at lookup
    cases lookup
    obtain ⟨n, rfl⟩ := intAdmission integer admitted
    exact ⟨n, rfl, projected⟩
  | value _ absent _ _ _ _ => rw [bound] at absent; contradiction

private theorem choose {file : File} {selector : FnDecl} {param : ParamDecl}
    {env : Env} {called input : Name} {type : String} {queue choice : Result}
    (found : file.fnNamed? called.text = some selector)
    (signature : selector.params = [param]) (plain : choiceOf? file param.type.text input.text = none)
    (bound : env.lookup input.text = some queue)
    (run : SourceEvaluates file true env (.call called [.path input []]) type choice) :
    SourceEvaluatesBody file true (bindParams selector.params [queue]) selector.steps selector.returnValue
      selector.result.text choice := by
  cases run with
  | call other args evaluated =>
    rw [found] at other
    cases other
    rw [signature] at args
    have values := singleArgument bound (fun _ member => by
      have same := List.mem_singleton.mp member
      exact same.symm ▸ plain) args
    exact values ▸ evaluated

private theorem eraseTurn {file : File} {selector eraser : FnDecl}
    {env : Env} {call queueName selected missed key : Name} {type : String}
    {rows : List Result} {choice next : Result} {element : String}
    (found : file.fnNamed? call.text = some eraser)
    (listed : file.listItem? type = some element)
    (checked : pairChecks file selector eraser type missed key = true)
    (queueBound : env.lookup queueName.text = some (.list rows))
    (choiceBound : env.lookup selected.text = some choice)
    (selectionRun : SourceEvaluatesBody file true (bindParams selector.params [.list rows])
      selector.steps selector.returnValue selector.result.text choice)
    (run : SourceEvaluates file true env (.call call [.path queueName [], .path selected [key]]) type next) :
    ∃ kept, next = .list kept ∧ kept.length < rows.length := by
  unfold pairChecks at checked
  split at checked
  next input queue needle field selectorParams eraserParams keyField =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne] at checked
    obtain ⟨_, queueType, _, different, integer, _, origin, erases⟩ := checked
    cases run with
    | call other arguments body =>
      rw [found] at other
      cases other
      rw [eraserParams] at arguments
      cases arguments with
      | cons first rest =>
        cases rest with
        | cons second tail =>
          cases tail
          have queuePlain : choiceOf? file queue.type.text queueName.text = none := by
            rw [queueType]
            exact CompatibilityScan.list_no_choice listed _
          have sourceQueue := RelationalGuards.read_bound_path queuePlain queueBound first
          simp only [Result.project, Option.some.injEq] at sourceQueue
          obtain ⟨n, keyValue, chosenKey⟩ := projectedInteger integer choiceBound second
          subst_vars
          obtain ⟨row, member, selectedKey⟩ := ChoiceKeyOrigin.checks_sound (rows := rows) origin
            (by simp [selectorParams, bindParams]) selectionRun chosenKey
          have erased := KeyedErasure.checks_shortens_int erases
            (by simp [eraserParams, bindParams])
            (by simp [eraserParams, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm different)])
            member selectedKey body
          exact erased
  next => contradiction

private theorem pickerSignature {file : File} {selector erase : FnDecl} {type : String} {missed key : Name}
    (checked : pairChecks file selector erase type missed key = true) :
    ∃ input, selector.params = [input] ∧ input.type.text = type ∧
      ChoiceKeyOrigin.startsMissing file selector input.name missed = true := by
  unfold pairChecks at checked
  split at checked
  next input queue needle field selectorParams _ _ =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
    exact ⟨input, selectorParams, checked.1, checked.2.2.2.2.2.1⟩
  next => contradiction

private theorem turnPicker {file : File} {selector missed accumulator : Name} {type : String}
    {body : ConditionalBranch Value} (checked : turnChecks file selector missed accumulator type body = true) :
    ∃ fn param, file.fnNamed? selector.text = some fn ∧ fn.params = [param] ∧ param.type.text = type ∧
      ChoiceKeyOrigin.startsMissing file fn param.name missed = true := by
  unfold turnChecks at checked
  split at checked
  next chosen ty select input subject skip hit pos steps returned =>
    split at checked
    next unchanged erase current selection key noWork doesWork =>
      simp only [Bool.and_eq_true, and_assoc] at checked
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, namedPair⟩ := checked
      obtain ⟨picker, found, nested⟩ := (Option.any_eq_true ..).mp namedPair
      obtain ⟨eraser, _, pair⟩ := (Option.any_eq_true ..).mp nested
      obtain ⟨input, params, same, seed⟩ := pickerSignature pair
      exact ⟨picker, input, found, params, same, seed⟩
    next => contradiction
  next => contradiction

private theorem empty_sound {file : File} {selector missed accumulator : Name} {type : String}
    {body : ConditionalBranch Value} (checked : turnChecks file selector missed accumulator type body = true) :
    Stops file selector.text missed.text (.list []) := by
  intro actual choice named evaluated
  obtain ⟨picker, input, found, params, _, seed⟩ := turnPicker checked
  rw [found] at named
  cases named
  exact ⟨[], ChoiceKeyOrigin.startsMissing_sound seed (by simp [params, bindParams]) evaluated⟩

private theorem turn_sound {file : File} {selector missed accumulator : Name} {type : String}
    {body : ConditionalBranch Value} {env : Env} {rows : List Result} {next : Result} {element : String}
    (nsd : NoStoredDefinedOps file)
    (checked : turnChecks file selector missed accumulator type body = true)
    (listed : file.listItem? type = some element)
    (bound : env.lookup accumulator.text = some (.list rows))
    (run : SourceEvaluatesBody file true env (body.steps.getD []) body.result type next) :
    ∃ kept, next = .list kept ∧
      (Stops file selector.text missed.text next ∨
        (¬ Stops file selector.text missed.text (.list rows) ∧ kept.length < rows.length)) := by
  unfold turnChecks at checked
  split at checked
  next chosen ty select input subject skip hit pos steps returned =>
    split at checked
    next unchanged erase current selection key noWork doesWork =>
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, List.isEmpty_iff,
        Option.isNone_iff_eq_none] at checked
      obtain ⟨sameSelect, sameInput, sameSubject, chosenApart, skipTag, hitTag, sameOld,
        ordinary, sameQueue, sameChoice, noSteps, hitSteps, namedPair⟩ := checked
      obtain ⟨picker, pickerNamed, nested⟩ := (Option.any_eq_true ..).mp namedPair
      obtain ⟨eraser, eraseNamed, pair⟩ := (Option.any_eq_true ..).mp nested
      obtain ⟨param, params, paramType, _⟩ := pickerSignature pair
      rw [steps, returned] at run
      cases run with
      | bind selected matched =>
        have noChoice : choiceOf? file param.type.text input.text = none := by
          rw [paramType]
          exact CompatibilityScan.list_no_choice listed _
        have selectionRun := choose (sameSelect.symm ▸ pickerNamed) params noChoice (sameInput.symm ▸ bound) selected
        cases matched with
        | ret dispatched =>
          cases dispatched with
          | matchGlobal _ missing _ _ _ _ => simp [sameSubject] at missing
          | matchLocal _ known picked branch =>
            simp [sameSubject] at known
            subst_vars
            rename_i tag fields arm enabled
            by_cases isMiss : (skip.tag.text == tag) = true
            · simp [isMiss] at picked
              subst arm
              rw [noSteps, noWork] at branch
              cases branch with
              | ret kept =>
                have actual := RelationalGuards.read_bound_path ordinary
                  (base := .list rows) (by
                    simp [sameOld, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm chosenApart), bound]) kept
                simp only [Result.project, Option.some.injEq] at actual
                refine ⟨rows, actual.symm, Or.inl ?_⟩
                intro actualPicker result named evaluated
                rw [pickerNamed] at named
                cases named
                rw [← actual] at evaluated
                have equal := body_deterministic nsd evaluated selectionRun
                exact ⟨fields, equal.trans (by rw [← beq_iff_eq.mp isMiss, skipTag])⟩
            · simp only [List.find?_cons, isMiss, List.find?_nil] at picked
              split at picked
              next isHit =>
                cases picked
                rw [hitSteps, doesWork] at branch
                cases branch with
                | ret evaluated =>
                  obtain ⟨kept, result, less⟩ := eraseTurn eraseNamed listed pair
                    (by simp [sameQueue, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm chosenApart), bound])
                    (by simp [sameChoice]) selectionRun evaluated
                  refine ⟨kept, result, Or.inr ⟨?_, less⟩⟩
                  intro finished
                  obtain ⟨actualFields, same⟩ := finished picker _ pickerNamed selectionRun
                  have wrong : tag = missed.text := (Result.tag.inj same).1
                  exact hitTag ((beq_iff_eq.mp isHit).trans wrong)
              next => contradiction
    next => contradiction
  next => contradiction

private def listWork : Result → Nat
  | .list rows => rows.length
  | _ => 0

private theorem fold_sound {file : File} {selector missed item accumulator : Name} {type : String}
    {body : ConditionalBranch Value} {env : Env} {rows : List Result} {result : Result} {element : String}
    (nsd : NoStoredDefinedOps file)
    (checked : turnChecks file selector missed accumulator type body = true)
    (listed : file.listItem? type = some element)
    (run : SourceEvaluatesFor file true env item.text accumulator.text body type (.items rows) (.list rows) result) :
    Stops file selector.text missed.text result := by
  refine run.exhaustsKeeping listWork (fun state => ∃ xs, state = .list xs)
    (Stops file selector.text missed.text) ?_ ?_ ⟨rows, rfl⟩ (Or.inr (Nat.le_refl _))
  · intro state valid empty
    obtain ⟨xs, rfl⟩ := valid
    have zero : xs = [] := List.length_eq_zero_iff.mp empty
    rw [zero]
    exact empty_sound checked
  · intro value state next valid step
    obtain ⟨xs, rfl⟩ := valid
    obtain ⟨kept, result, progress⟩ := turn_sound (rows := xs) nsd checked listed (by simp) step
    refine ⟨⟨kept, result⟩, ?_⟩
    simpa [result, listWork] using progress

private theorem isList {file : File} {type element : String} {r : Result}
    (listed : file.listItem? type = some element) (shape : HasShape file r type) :
    ∃ xs, r = .list xs := by
  obtain ⟨decl, item, nonEmpty, named, body, same⟩ := File.listItem_some listed
  cases shape with
  | list => exact ⟨_, rfl⟩
  | range found _ _ _ => cases decl; simp_all [File.rangeItem?]
  | number found declared _ | decimal found declared _ | text found declared _ | parts found declared _ | tag found declared _ _ =>
    rw [named] at found
    cases found
    simp [body] at declared

private theorem oneShape {file : File} {args : List Result} {param : ParamDecl}
    (shape : ShapeArgs file args [param]) : ∃ arg, args = [arg] ∧ HasShape file arg param.type.text := by
  cases shape with
  | cons head tail => cases tail; exact ⟨_, rfl, head⟩

private theorem checks_sound {file : File} {fn : FnDecl} {selector missed : Name}
    {args : List Result} {result : Result} (nsd : NoStoredDefinedOps file)
    (shapes : ShapeArgs file args fn.params) (checked : checks file fn selector missed = true)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    Stops file selector.text missed.text result ∧
      (bindParams fn.params args).lookup missed.text = none ∧ missed.text ≠ "result" ∧
      ∃ picker param element, file.fnNamed? selector.text = some picker ∧ picker.params = [param] ∧
        file.listItem? param.type.text = some element := by
  unfold checks at checked
  split at checked
  next param item collection ty accumulator seed body pos signature steps returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne,
      Option.isSome_iff_exists, Option.isNone_iff_eq_none] at checked
    obtain ⟨sameType, paramType, ⟨element, listed⟩, sameCollection, sameSeed, plainCollection, plainSeed,
      _, noParam, noResult, bodyChecked⟩ := checked
    subst ty
    rw [signature] at shapes
    obtain ⟨argument, rfl, argShape⟩ := oneShape shapes
    obtain ⟨rows, rfl⟩ := isList (paramType ▸ listed) argShape
    obtain ⟨picker, input, pickerFound, pickerParams, pickerType, _⟩ := turnPicker bodyChecked
    have bound : (bindParams fn.params [.list rows]).lookup param.name.text = some (.list rows) := by
      simp [signature, bindParams]
    refine ⟨?_, ?_, noResult, picker, input, element, pickerFound, pickerParams, pickerType ▸ listed⟩
    · rw [steps, returned] at run
      cases run with
      | ret evaluated =>
        cases evaluated with
        | forValue _ collectionRun cursor initial folded =>
          have source := RelationalGuards.read_bound_path plainCollection (sameCollection.symm ▸ bound) collectionRun
          have seedRead := RelationalGuards.read_bound_path plainSeed (sameSeed.symm ▸ bound) initial
          simp only [Result.project, Option.some.injEq] at source seedRead
          subst_vars
          simp only [ForCursor.ofResult, Option.some.injEq] at cursor
          subst_vars
          exact fold_sound nsd bodyChecked listed folded
    · simp [signature, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm noParam)]
  next => contradiction

/-- When the pure comparison call returns, the actual guarantee on the
drained list holds. No bounded enumeration of the queue is used. -/
theorem proves_sound {file : File} {fn : FnDecl} {claim : Claim} {args : List Result} {result : Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : proves file fn claim = true) (answered : Answers file fn claim args result)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    claim.each = none ∧ expressionTrue file (("result", result) :: bindParams fn.params args) claim = true := by
  have known := answered checked
  unfold proves at checked
  split at checked
  next selector resultName missed given each holds =>
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨root, drain⟩ := checked
    obtain ⟨stops, missing, apart, picker, input, element, named, params, listed⟩ :=
      checks_sound nsd shapes drain run
    let env := ("result", result) :: bindParams fn.params args
    have onlyResult : env.lookup resultName.text = some result := by simp [env, root]
    have unbound : env.lookup missed.text = none := by
      simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr apart, missing]
    change (conditionValue file env claim.holds).isSome = true at known
    rw [holds] at known
    refine ⟨each, ?_⟩
    change expressionTrue file env claim = true
    cases found : evalSourceValue file true claimFuel env (.call selector [.path resultName []]) "" with
    | none => simp [conditionValue, claimValue, found] at known
    | some choice =>
      have evaluated := evalSourceValue_sound file true claimFuel env _ _ _ found
      have body := choose named params (CompatibilityScan.list_no_choice listed _) onlyResult evaluated
      obtain ⟨fields, same⟩ := stops picker choice named body
      have read : claimValue file env (.call selector [.path resultName []]) =
          some (ClaimValue.ofResult (.tag missed.text fields)) := by simp [claimValue, found, same]
      simp [expressionTrue, given, holds, conditionValue, read, claimValue, unbound,
        ClaimValue.ofResult, compareClaim]
  next => contradiction

end Buttermilk.Verification.RankedListDrain
