import Buttermilk.KeyedUniqueness
import Buttermilk.Determinism

/-! A compatibility scan compares every earlier row with a proposed row.
A failing comparison makes the scan fail permanently. -/

namespace Buttermilk.CompatibilityScan

structure Plan where
  scanner : FnDecl
  compareFn : FnDecl
  listType : String
  itemType : String
  allowed : String
  rejected : String

def Plan.verdict (p : Plan) (ok : Bool) : String :=
  if ok then p.allowed else p.rejected

/-- A completed comparison of two rows returned its allowed tag. -/
def Plan.rel (file : File) (p : Plan) (old row : Result) : Prop :=
  ∃ fields, SourceEvaluatesBody file true (bindParams p.compareFn.params [old, row])
    p.compareFn.steps p.compareFn.returnValue p.compareFn.result.text (.tag p.allowed fields)

def namedTag (file : File) (type tag : String) : Bool :=
  (choiceOf? file type tag).any (·.parts.isEmpty)

theorem namedTag_sound {file : File} {type tag : String}
    (proof : namedTag file type tag = true) : ∃ c, choiceOf? file type tag = some c :=
  let ⟨c, found, _⟩ := (Option.any_eq_true ..).mp proof
  ⟨c, found⟩

theorem list_no_choice {file : File} {type elem : String} (listed : file.listItem? type = some elem)
    (name : String) : choiceOf? file type name = none := by
  obtain ⟨decl, _, _, named, body, _⟩ := File.listItem_some listed
  cases decl
  simp_all [choiceOf?]

private def turnChecks (file : File) (p : Plan) (item acc target : Name) (body : ConditionalBranch Value) : Bool :=
  match body.steps.getD [], body.result with
  | [.bind decision ty (.call compare [.path old [], .path candidate []])],
    .matchValue subject [] [⟨ok, okSteps, .path keep []⟩, ⟨bad, badSteps, .path reject []⟩] _ =>
    compare.text == p.compareFn.name.text &&
      ty.text == p.compareFn.result.text &&
      old.text == item.text && candidate.text == target.text && decision.text == subject.text &&
      decision.text != acc.text && ok.text == p.allowed && bad.text == p.rejected &&
      (okSteps.getD []).isEmpty && (badSteps.getD []).isEmpty &&
      keep.text == acc.text && reject.text == p.rejected &&
      (choiceOf? file p.scanner.result.text keep.text).isNone &&
      namedTag file p.scanner.result.text reject.text
  | _, _ => false

private def checks (file : File) (p : Plan) : Bool :=
  match p.scanner.params, p.scanner.steps, p.scanner.returnValue with
  | [rows, target], [], .forValue item (.path list []) listType acc (.path initial []) body _ =>
    list.text == rows.name.text && listType == rows.type.text && listType == p.listType &&
      file.listItem? listType == some p.itemType && target.type.text == p.itemType &&
      p.compareFn.params.map (·.type.text) == [p.itemType, p.itemType] &&
      initial.text == p.allowed &&
      p.allowed != p.rejected && namedTag file p.scanner.result.text p.allowed &&
      item.text != acc.text && item.text != target.name.text && acc.text != target.name.text &&
      rows.name.text != target.name.text &&
      (choiceOf? file p.itemType item.text).isNone &&
      (choiceOf? file p.itemType target.name.text).isNone &&
      turnChecks file p item acc target.name body
  | _, _, _ => false

private def candidate (file : File) (scanner : FnDecl) : Option Plan :=
  match scanner.returnValue with
  | .forValue _ _ listType _ (.path allowed []) body _ => do
    let [.bind _ _ (.call compare _)] := body.steps.getD [] | none
    let .matchValue _ [] [_, rejected] _ := body.result | none
    let compareFn ← file.fnNamed? compare.text
    let itemType ← file.listItem? listType
    if compare.text == compareFn.name.text then
      some ⟨scanner, compareFn, listType, itemType, allowed.text, rejected.tag.text⟩
    else none
  | _ => none

/-- Read the checked fold and the exact comparison function it calls. -/
def fromScanner (file : File) (scanner : FnDecl) : Option Plan :=
  (candidate file scanner).filter (checks file)

theorem signature {file : File} {scanner : FnDecl} {p : Plan}
    (found : fromScanner file scanner = some p) :
    p.scanner = scanner ∧ scanner.params.map (·.type.text) = [p.listType, p.itemType] ∧
    file.listItem? p.listType = some p.itemType ∧
    file.fnNamed? p.compareFn.name.text = some p.compareFn ∧ p.allowed ≠ p.rejected := by
  obtain ⟨parsed, checked⟩ := Option.filter_eq_some_iff.mp found
  have facts : p.scanner = scanner ∧ file.fnNamed? p.compareFn.name.text = some p.compareFn := by
    unfold candidate at parsed
    split at parsed <;> try contradiction
    split at parsed <;> try contradiction
    split at parsed <;> try contradiction
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨callee, named, _, _, accepted⟩ := parsed
    split at accepted <;> try contradiction
    rename_i same
    cases accepted
    exact ⟨rfl, (beq_iff_eq.mp same) ▸ named⟩
  unfold checks at checked
  split at checked
  next rows target item listName listType acc initial body pos params steps result =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at checked
    obtain ⟨_, inputType, sameList, listed, targetType, _, _, tags, _, _, _, _, _, _, _, _⟩ := checked
    exact ⟨facts.1, by simp [← facts.1, params, ← inputType, sameList, targetType],
      by simpa [sameList] using listed, facts.2, tags⟩
  next => contradiction


theorem callTwo {file : File} {f : FnDecl} {env : List (String × Result)}
    {name : Name} {a b : Value} {type : String} {r : Result}
    (named : file.fnNamed? name.text = some f)
    (run : SourceEvaluates file true env (.call name [a, b]) type r) :
    ∃ x y tx ty, f.params.map (·.type.text) = [tx, ty] ∧
      SourceEvaluates file true env a tx x ∧ SourceEvaluates file true env b ty y ∧
      SourceEvaluatesBody file true (bindParams f.params [x, y]) f.steps f.returnValue f.result.text r := by
  cases run with
  | call found args body =>
    rw [named] at found
    cases found
    generalize typeList : f.params.map (·.type.text) = types at args
    cases args with
    | cons first rest =>
      cases rest with
      | cons second last =>
        cases last
        exact ⟨_, _, _, _, rfl, first, second, body⟩

private theorem turns {file : File} {p : Plan} {item acc target : Name} {body : ConditionalBranch Value}
    {env : List (String × Result)} {old proposed next : Result} {before : Bool}
    (named : file.fnNamed? p.compareFn.name.text = some p.compareFn)
    (nsd : NoStoredDefinedOps file) (tags : p.allowed ≠ p.rejected)
    (itemAcc : item.text ≠ acc.text) (targetItem : target.text ≠ item.text) (targetAcc : target.text ≠ acc.text)
    (plainItem : choiceOf? file p.itemType item.text = none)
    (plainTarget : choiceOf? file p.itemType target.text = none)
    (types : p.compareFn.params.map (·.type.text) = [p.itemType, p.itemType])
    (read : env.lookup target.text = some proposed)
    (checked : turnChecks file p item acc target body = true)
    (run : SourceEvaluatesBody file true
      ((acc.text, .tag (p.verdict before) []) :: (item.text, old) :: env)
      (body.steps.getD []) body.result p.scanner.result.text next) :
    ∃ ok, next = .tag (p.verdict ok) [] ∧
      (ok = true ↔ before = true ∧ p.rel file old proposed) := by
  unfold turnChecks at checked
  split at checked
  next decision ty compare oldName candidate subject ok okSteps keep bad badSteps reject pos steps result =>
    rw [steps, result] at run
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff, Option.isNone_iff_eq_none, and_assoc] at checked
    obtain ⟨compareEq, typeEq, oldEq, candidateEq, subjectEq, decisionAcc, okEq, badEq, emptyOK, emptyBad,
      keepEq, rejectEq, plain, badTag⟩ := checked
    cases run with
    | bind decisionRun returned =>
      cases decisionRun with
      | call found inputs evaluated =>
        have callName : file.fnNamed? compare.text = some p.compareFn := by simpa [compareEq] using named
        rw [callName] at found
        cases found
        rw [types] at inputs
        cases inputs with
        | cons oldRun rest =>
          cases rest with
          | cons rowRun empty =>
            cases empty
            have oldRead : List.lookup oldName.text ((acc.text, .tag (p.verdict before) []) :: (item.text, old) :: env) =
                some old := by simp [List.lookup_cons, oldEq, beq_eq_false_iff_ne.mpr itemAcc]
            have candidateRead : List.lookup candidate.text ((acc.text, .tag (p.verdict before) []) :: (item.text, old) :: env) =
                some proposed := by
              simp [List.lookup_cons, candidateEq, beq_eq_false_iff_ne.mpr targetItem,
                beq_eq_false_iff_ne.mpr targetAcc, read]
            have oldValue := KeyedUniqueness.boundPath (oldEq.symm ▸ plainItem) oldRead oldRun
            have rowValue := KeyedUniqueness.boundPath (candidateEq.symm ▸ plainTarget) candidateRead rowRun
            rw [oldValue, rowValue] at evaluated
            cases returned with
            | ret returned =>
              cases returned with
              | matchGlobal _ absent _ _ _ _ => simp [← subjectEq] at absent
              | matchLocal runtime seen arm branch =>
                rename_i tag fields written
                simp only [List.lookup_cons, ← subjectEq, beq_self_eq_true, Option.some.injEq] at seen
                subst seen
                by_cases allowed : tag = p.allowed
                · have picked : written = ⟨ok, okSteps, .path keep []⟩ := by
                    simpa [okEq, allowed] using arm.symm
                  subst written
                  rw [emptyOK] at branch
                  cases branch with
                  | ret ev =>
                    have keepRead : List.lookup keep.text
                        ((decision.text, .tag tag fields) :: (acc.text, .tag (p.verdict before) []) :: (item.text, old) :: env) =
                          some (.tag (p.verdict before) []) := by
                      simp [List.lookup_cons, keepEq, beq_eq_false_iff_ne.mpr (Ne.symm decisionAcc)]
                    refine ⟨before, KeyedUniqueness.boundPath plain keepRead ev, ?_⟩
                    have related : p.rel file old proposed := ⟨fields, allowed ▸ evaluated⟩
                    simp [related]
                · have rejected : tag = p.rejected := by
                    by_cases different : tag = p.rejected
                    · exact different
                    · simp [okEq, badEq, beq_eq_false_iff_ne.mpr (Ne.symm allowed),
                        beq_eq_false_iff_ne.mpr (Ne.symm different)] at arm
                  have picked : written = ⟨bad, badSteps, .path reject []⟩ := by
                    simpa [okEq, badEq, rejected, beq_eq_false_iff_ne.mpr tags] using arm.symm
                  subst written
                  rw [emptyBad] at branch
                  cases branch with
                  | ret ev =>
                    obtain ⟨choice, checked⟩ := namedTag_sound badTag
                    have value := evaluates_deterministic nsd
                      (SourceEvaluates.tagAlone (env := _) checked) ev
                    refine ⟨false, by simpa [Plan.verdict, rejectEq] using value.symm, ?_⟩
                    simp only [Bool.false_eq_true, false_iff, not_and]
                    intro _ related
                    obtain ⟨otherFields, other⟩ := related
                    have same := body_deterministic nsd evaluated other
                    exact tags ((Result.tag.inj same).1.symm.trans rejected)
  next => contradiction

private theorem foldChecks {file : File} {p : Plan} {item acc target : Name} {body : ConditionalBranch Value}
    {env : List (String × Result)} {proposed result : Result} {before : Bool} {remaining : List Result}
    (named : file.fnNamed? p.compareFn.name.text = some p.compareFn)
    (nsd : NoStoredDefinedOps file) (tags : p.allowed ≠ p.rejected)
    (itemAcc : item.text ≠ acc.text) (targetItem : target.text ≠ item.text) (targetAcc : target.text ≠ acc.text)
    (plainItem : choiceOf? file p.itemType item.text = none)
    (plainTarget : choiceOf? file p.itemType target.text = none)
    (types : p.compareFn.params.map (·.type.text) = [p.itemType, p.itemType])
    (read : env.lookup target.text = some proposed)
    (checked : turnChecks file p item acc target body = true)
    (run : SourceEvaluatesFor file true env item.text acc.text body p.scanner.result.text
      (.items remaining) (.tag (p.verdict before) []) result) :
    ∃ ok, result = .tag (p.verdict ok) [] ∧
      (ok = true ↔ before = true ∧ ∀ old ∈ remaining, p.rel file old proposed) := by
  induction remaining generalizing before result with
  | nil =>
    cases run with
    | done => exact ⟨before, rfl, by simp⟩
    | next advance => simp [ForCursor.advance] at advance
  | cons head rest ih =>
    cases run with
    | done advance => simp [ForCursor.advance] at advance
    | next advance turn more =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
      obtain ⟨rfl, rfl⟩ := advance
      obtain ⟨ok, nextState, headFact⟩ := turns named nsd tags itemAcc targetItem targetAcc
        plainItem plainTarget types read checked turn
      rw [nextState] at more
      obtain ⟨verdict, same, restFact⟩ := ih more
      exact ⟨verdict, same, by simp [restFact, headFact, and_assoc]⟩

/-- The scan accepts precisely when every earlier row is compatible with the
proposed row, for any completed evaluation. -/
theorem fromScanner_sound {file : File} {scanner : FnDecl} {p : Plan}
    {rows : List Result} {proposed result : Result}
    (found : fromScanner file scanner = some p) (nsd : NoStoredDefinedOps file)
    (run : SourceEvaluatesBody file true (bindParams scanner.params [.list rows, proposed])
      scanner.steps scanner.returnValue scanner.result.text result) :
    ∃ ok, result = .tag (p.verdict ok) [] ∧
      (ok = true ↔ ∀ old ∈ rows, p.rel file old proposed) := by
  obtain ⟨same, _, _, named, tags⟩ := signature found
  obtain ⟨_, checked⟩ := Option.filter_eq_some_iff.mp found
  rw [← same] at run
  unfold checks at checked
  split at checked
  next listParam target item listName listType acc initial body pos params steps returned =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none, and_assoc] at checked
    obtain ⟨listEq, _, _, listed, _, types, initialEq, _, initialTag, itemAcc, itemTarget, accTarget, listTarget,
      plainItem, plainTarget, turn⟩ := checked
    rw [steps, returned, params] at run
    cases run with
    | ret run =>
      cases run with
      | forValue _ collection cursor start folded =>
        have read : List.lookup listName.text (bindParams [listParam, target] [.list rows, proposed]) =
            some (.list rows) := by simp [bindParams, listEq]
        have initRows := KeyedUniqueness.boundPath (list_no_choice listed _) read collection
        subst initRows
        simp [ForCursor.ofResult] at cursor
        subst cursor
        obtain ⟨_, initialChoice⟩ := namedTag_sound initialTag
        have initState := evaluates_deterministic nsd (SourceEvaluates.tagAlone (initialEq.symm ▸ initialChoice)) start
        rw [← initState, initialEq] at folded
        have readTarget : List.lookup target.name.text (bindParams [listParam, target] [.list rows, proposed]) =
            some proposed := by
          simp [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm listTarget)]
        have into := foldChecks (before := true) named nsd tags itemAcc (Ne.symm itemTarget) (Ne.symm accTarget)
          plainItem plainTarget types readTarget turn folded
        simpa using into
  next => contradiction

end Buttermilk.CompatibilityScan
