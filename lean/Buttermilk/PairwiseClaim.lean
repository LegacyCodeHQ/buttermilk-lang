import Buttermilk.CompatibilityScan
import Buttermilk.InvariantFold
import Buttermilk.PairwisePreservation
import Buttermilk.ClaimValue
import Buttermilk.FieldRanges
import Buttermilk.ChoiceClaim

/-! Recognize a prefix audit that compares a row with all preceding rows
before keeping it. Its successful verdict means pairwise compatibility. -/

namespace Buttermilk.Verification.PairwiseClaim

open PairwisePreservation CompatibilityScan
open RelationalGuards (fieldSite fieldSite_sound)

structure Plan where
  predicate : FnDecl
  scan : CompatibilityScan.Plan
  seenField : Name
  valid : String
  invalid : String

def Plan.good (p : Plan) (seen : List Result) : Result :=
  .tag p.valid [(p.seenField.text, .list seen)]

def Plan.bad (p : Plan) : Result := .tag p.invalid []

def Plan.certifies (file : File) (p : Plan) (seen : List Result) (result : Result) : Prop :=
  (result = p.good seen ∧ seen.Pairwise (p.scan.rel file)) ∨
  (result = p.bad ∧ ¬ seen.Pairwise (p.scan.rel file))

private def scanArmChecks (file : File) (p : Plan) (row seen : Name) (arm : MatchArm Value) : Bool :=
  match arm.steps.getD [], arm.result with
  | [.bind decision ty (.call scanner [.path prior [field], .path current []])],
    .matchValue subject []
        [⟨allowed, freeSteps, .tag valid [(retained, .listAppend (.path original [part]) (.path added []) _ listType)]⟩,
         ⟨rejected, busySteps, .path failure []⟩] _ =>
    scanner.text == p.scan.scanner.name.text && ty.text == p.scan.scanner.result.text &&
      prior.text == seen.text && field.text == p.seenField.text && current.text == row.text &&
      subject.text == decision.text && decision.text != seen.text && decision.text != row.text &&
      allowed.text == p.scan.allowed && rejected.text == p.scan.rejected &&
      (freeSteps.getD []).isEmpty && (busySteps.getD []).isEmpty &&
      valid.text == p.valid && retained.text == p.seenField.text &&
      original.text == seen.text && part.text == p.seenField.text && added.text == row.text &&
      listType == p.scan.listType && failure.text == p.invalid &&
      namedTag file p.predicate.result.text p.invalid
  | _, _ => false

private def loopChecks (file : File) (p : Plan) (row seen : Name) (body : ConditionalBranch Value) : Bool :=
  match body.steps.getD [], body.result with
  | [], .matchValue subject [] [valid, ⟨invalid, steps, .path failure []⟩] _ =>
    subject.text == seen.text && valid.tag.text == p.valid && invalid.text == p.invalid &&
      (steps.getD []).isEmpty && failure.text == p.invalid &&
      namedTag file p.predicate.result.text p.invalid && scanArmChecks file p row seen valid
  | _, _ => false

private def checks (file : File) (p : Plan) : Bool :=
  match p.predicate.params, p.predicate.steps, p.predicate.returnValue with
  | [rows], [], .forValue row (.path input []) listType seen (.tag valid [(field, .list [] _)]) body _ =>
    input.text == rows.name.text && listType == rows.type.text && listType == p.scan.listType &&
      field.text == p.seenField.text && valid.text == p.valid && p.valid != p.invalid &&
      row.text != seen.text && (choiceOf? file p.scan.itemType row.text).isNone &&
      loopChecks file p row seen body
  | _, _, _ => false

private def candidate (file : File) (f : FnDecl) : Option Plan :=
  match f.returnValue with
  | .forValue _ _ _ _ (.tag valid [(field, _)]) body _ => do
    let .matchValue _ [] [good, bad] _ := body.result | none
    let [.bind _ _ (.call callee _)] := good.steps.getD [] | none
    let scanner ← file.fnNamed? callee.text
    let scan ← fromScanner file scanner
    if callee.text == scanner.name.text then
      some ⟨f, scan, field, valid.text, bad.tag.text⟩
    else none
  | _ => none

def fromPredicate (file : File) (f : FnDecl) : Option Plan :=
  (candidate file f).filter (checks file)

theorem predicate_scan {file : File} {f : FnDecl} {p : Plan}
    (parsed : fromPredicate file f = some p) :
    p.predicate = f ∧ file.fnNamed? p.scan.scanner.name.text = some p.scan.scanner ∧
      fromScanner file p.scan.scanner = some p.scan := by
  obtain ⟨parsed, _⟩ := Option.filter_eq_some_iff.mp parsed
  unfold candidate at parsed
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨scanner, named, plan, checked, accepted⟩ := parsed
  split at accepted <;> try contradiction
  rename_i sameName
  cases accepted
  obtain ⟨same, _⟩ := CompatibilityScan.signature checked
  subst scanner
  exact ⟨rfl, (beq_iff_eq.mp sameName) ▸ named, checked⟩

private theorem projectBound {file : File} {env : List (String × Result)} {head : Name} {field : Name}
    {type : String} {r value part : Result} (read : env.lookup head.text = some value)
    (derived : value.project [field] = some part)
    (run : SourceEvaluates file true env (.path head [field]) type r) : r = part := by
  cases run with
  | param _ bound fieldRun _ =>
    rw [read] at bound
    cases bound
    exact Option.some.inj (fieldRun.symm.trans derived)
  | value _ missing _ _ _ _ => simp [read] at missing

private theorem projectGood {p : Plan} (seen : List Result) {field : Name}
    (same : field.text = p.seenField.text) : (p.good seen).project [field] = some (.list seen) := by
  simp [Plan.good, Result.project, List.lookup_cons, same]

private theorem appendArm {file : File} {p : Plan} {row seen : Name} {arm : MatchArm Value}
    {env : List (String × Result)} {older : List Result} {item result : Result}
    (nsd : NoStoredDefinedOps file)
    (named : file.fnNamed? p.scan.scanner.name.text = some p.scan.scanner)
    (scan : fromScanner file p.scan.scanner = some p.scan)
    (prior : env.lookup seen.text = some (p.good older))
    (current : env.lookup row.text = some item)
    (plainRow : choiceOf? file p.scan.itemType row.text = none)
    (valid : older.Pairwise (p.scan.rel file))
    (checked : scanArmChecks file p row seen arm = true)
    (run : SourceEvaluatesBody file true env (arm.steps.getD []) arm.result p.predicate.result.text result) :
    p.certifies file (older ++ [item]) result := by
  unfold scanArmChecks at checked
  split at checked
  next decision ty scanner previous field rowName subject allowed freeSteps good retained original part added method listType
    rejected busySteps failure pos steps returned =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff, and_assoc] at checked
    obtain ⟨scannerEq, tyEq, previousEq, fieldEq, rowEq, subjectEq, decisionSeen, decisionRow,
      allowedEq, rejectedEq, freeEmpty, busyEmpty, goodEq, retainedEq, originalEq, partEq, addedEq,
      typeEq, failureEq, failureTag⟩ := checked
    obtain ⟨_, params, listed, _, distinct⟩ := CompatibilityScan.signature scan
    rw [steps, returned] at run
    cases run with
    | bind decide branches =>
      have actualScanner : file.fnNamed? scanner.text = some p.scan.scanner := by
        simpa [scannerEq] using named
      obtain ⟨xs, x, xt, yt, actualTypes, evaluatedList, evaluatedItem, evaluated⟩ := callTwo actualScanner decide
      have sameX := projectBound (previousEq.symm ▸ prior) (projectGood older fieldEq) evaluatedList
      rw [params] at actualTypes
      have itemTypeEq := (List.cons.inj (List.cons.inj actualTypes).2).1
      have noChoice : choiceOf? file yt rowName.text = none := by simpa [rowEq, ← itemTypeEq] using plainRow
      have sameItem := KeyedUniqueness.boundPath noChoice (rowEq.symm ▸ current) evaluatedItem
      rw [sameX, sameItem] at evaluated
      obtain ⟨accepted, value, available⟩ := fromScanner_sound scan nsd evaluated
      rw [value] at branches
      cases branches with
      | ret eval =>
        cases eval with
        | matchGlobal _ absent _ _ _ _ => simp [← subjectEq] at absent
        | matchLocal _ actual picked branch =>
          simp only [List.lookup_cons, ← subjectEq, beq_self_eq_true, Option.some.injEq] at actual
          have sameTag := (Result.tag.inj actual).1
          rw [← sameTag] at picked
          cases accepted
          · simp [CompatibilityScan.Plan.verdict, allowedEq, rejectedEq, beq_eq_false_iff_ne.mpr distinct] at picked
            rw [← picked, busyEmpty] at branch
            cases branch with
            | ret eval =>
              obtain ⟨_, declared⟩ := namedTag_sound failureTag
              have same := evaluates_deterministic nsd (SourceEvaluates.tagAlone (failureEq.symm ▸ declared)) eval
              refine Or.inr ⟨by simpa [Plan.bad, failureEq] using same.symm, ?_⟩
              intro compatible
              have everyone := (List.pairwise_append.mp compatible).2.2
              exact (by simpa using available : ¬ ∀ old ∈ older, p.scan.rel file old item)
                (fun old member => everyone old member item (by simp))
          · simp [CompatibilityScan.Plan.verdict, allowedEq] at picked
            rw [← picked, freeEmpty] at branch
            cases branch with
            | ret eval =>
              cases eval with
              | tag fields =>
                generalize shape : file.choicePartTypes p.predicate.result.text good.text = types at fields
                cases fields with
                | cons head remaining =>
                  cases remaining
                  cases head with
                  | listAppend listedAppend listedRun addedRun =>
                    have oldRead : List.lookup original.text
                        ((decision.text, .tag (p.scan.verdict true) []) :: env) = some (p.good older) := by
                      simp [List.lookup_cons, originalEq, beq_eq_false_iff_ne.mpr (Ne.symm decisionSeen), prior]
                    have oldList := projectBound oldRead (projectGood older partEq) listedRun
                    have thisRead : List.lookup added.text ((decision.text, .tag (p.scan.verdict true) []) :: env) =
                        some item := by
                      simp [List.lookup_cons, addedEq, beq_eq_false_iff_ne.mpr (Ne.symm decisionRow), current]
                    have typeSame := Option.some.inj (listedAppend.symm.trans (typeEq.symm ▸ listed))
                    have thisItem := KeyedUniqueness.boundPath (by simpa [addedEq, typeSame] using plainRow) thisRead addedRun
                    have everyone : ∀ old ∈ older, p.scan.rel file old item := available.mp rfl
                    exact Or.inl ⟨by simp [Plan.good, goodEq, retainedEq, Result.list.inj oldList, thisItem, appendItem],
                      append_preserves valid everyone⟩
  next => contradiction


private theorem auditStep {file : File} {p : Plan} {row seen : Name} {body : ConditionalBranch Value}
    {env : List (String × Result)} {older : List Result} {item state result : Result}
    (nsd : NoStoredDefinedOps file)
    (named : file.fnNamed? p.scan.scanner.name.text = some p.scan.scanner)
    (scan : fromScanner file p.scan.scanner = some p.scan) (distinct : p.valid ≠ p.invalid)
    (apart : row.text ≠ seen.text) (plainRow : choiceOf? file p.scan.itemType row.text = none)
    (valid : p.certifies file older state) (checked : loopChecks file p row seen body = true)
    (run : SourceEvaluatesBody file true ((seen.text, state) :: (row.text, item) :: env)
      (body.steps.getD []) body.result p.predicate.result.text result) :
    p.certifies file (older ++ [item]) result := by
  unfold loopChecks at checked
  split at checked
  next subject good bad steps failure pos bodySteps ret =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] at checked
    obtain ⟨subjectEq, goodEq, badEq, empty, failureEq, failureTag, armCheck⟩ := checked
    rw [bodySteps, ret] at run
    cases run with
    | ret matched =>
      cases matched with
      | matchGlobal _ absent _ _ _ _ => simp [subjectEq] at absent
      | matchLocal _ actual chosen evaluated =>
        simp only [List.lookup_cons, subjectEq, beq_self_eq_true, Option.some.injEq] at actual
        rcases valid with ⟨goodState, compatible⟩ | ⟨badState, incompatible⟩
        · rw [goodState] at actual evaluated
          have tagEq := (Result.tag.inj actual).1
          rw [← tagEq] at chosen
          simp [Plan.good, goodEq] at chosen
          rw [← chosen] at evaluated
          have priorRead : List.lookup seen.text ((seen.text, p.good older) :: (row.text, item) :: env) =
              some (p.good older) := by simp
          have currentRead : List.lookup row.text ((seen.text, p.good older) :: (row.text, item) :: env) =
              some item := by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart]
          exact appendArm nsd named scan priorRead currentRead plainRow compatible armCheck evaluated
        · rw [badState] at actual evaluated
          have tagEq := (Result.tag.inj actual).1
          rw [← tagEq] at chosen
          simp [Plan.bad, goodEq, badEq, beq_eq_false_iff_ne.mpr distinct] at chosen
          rw [← chosen, empty] at evaluated
          cases evaluated with
          | ret ev =>
            obtain ⟨_, declared⟩ := namedTag_sound failureTag
            have same := evaluates_deterministic nsd (SourceEvaluates.tagAlone (failureEq.symm ▸ declared)) ev
            exact Or.inr ⟨by simpa [Plan.bad, failureEq] using same.symm,
              fun accepted => incompatible (List.pairwise_append.mp accepted).1⟩
  next => contradiction

private theorem auditFold {file : File} {p : Plan} {row seen : Name} {body : ConditionalBranch Value}
    {env : List (String × Result)} {older pending : List Result} {state result : Result}
    (nsd : NoStoredDefinedOps file)
    (named : file.fnNamed? p.scan.scanner.name.text = some p.scan.scanner)
    (scan : fromScanner file p.scan.scanner = some p.scan) (distinct : p.valid ≠ p.invalid)
    (apart : row.text ≠ seen.text) (plainRow : choiceOf? file p.scan.itemType row.text = none)
    (valid : p.certifies file older state) (checked : loopChecks file p row seen body = true)
    (run : SourceEvaluatesFor file true env row.text seen.text body p.predicate.result.text
      (.items pending) state result) :
    p.certifies file (older ++ pending) result := by
  induction pending generalizing older state result with
  | nil =>
    cases run with
    | done => simpa using valid
    | next advance => simp [ForCursor.advance] at advance
  | cons first rest ih =>
    cases run with
    | done advance => simp [ForCursor.advance] at advance
    | next advance turn continued =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
      obtain ⟨rfl, rfl⟩ := advance
      have step := auditStep nsd named scan distinct apart plainRow valid checked turn
      simpa [List.append_assoc] using ih step continued

theorem predicate_signature {file : File} {f : FnDecl} {p : Plan}
    (found : fromPredicate file f = some p) :
    f.params.map (·.type.text) = [p.scan.listType] ∧ p.valid ≠ p.invalid := by
  obtain ⟨same, _⟩ := predicate_scan found
  obtain ⟨_, checked⟩ := Option.filter_eq_some_iff.mp found
  unfold checks at checked
  split at checked
  next rows row input listType seen valid field pos1 pos2 body pos params steps ret =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne] at checked
    obtain ⟨_, ty, typeEq, _, _, distinct, _, _, _⟩ := checked
    exact ⟨by simp [← same, params, ← ty, typeEq], distinct⟩
  next => contradiction

/-- A completed evaluation of the prefix audit computes the pairwise
relation, with the confirmed prefix retained on a successful scan. -/
theorem predicate_sound {file : File} {f : FnDecl} {p : Plan} {rows : List Result} {result : Result}
    (found : fromPredicate file f = some p) (nsd : NoStoredDefinedOps file)
    (run : SourceEvaluatesBody file true (bindParams f.params [.list rows]) f.steps f.returnValue f.result.text result) :
    p.certifies file rows result := by
  obtain ⟨same, named, scan⟩ := predicate_scan found
  obtain ⟨_, _, listed, _⟩ := CompatibilityScan.signature scan
  obtain ⟨_, checked⟩ := Option.filter_eq_some_iff.mp found
  rw [← same] at run
  unfold checks at checked
  split at checked
  next param row input listType seen valid field initialPos body pos params steps ret =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at checked
    obtain ⟨inputEq, _, typeEq, fieldEq, validEq, distinct, apart, plainRow, loop⟩ := checked
    rw [params, steps, ret] at run
    cases run with
    | ret run =>
      cases run with
      | forValue _ collection cursor start folded =>
        have read : List.lookup input.text (bindParams [param] [.list rows]) = some (.list rows) := by
          simp [bindParams, inputEq]
        have initRows := KeyedUniqueness.boundPath (list_no_choice (typeEq.symm ▸ listed) _) read collection
        subst initRows
        simp [ForCursor.ofResult] at cursor
        subst cursor
        cases start with
        | tag fields =>
          generalize types : file.choicePartTypes p.predicate.result.text valid.text = ts at fields
          cases fields with
          | cons item items =>
            cases items
            cases item with
            | list entries =>
              cases entries
              have empty : p.certifies file [] (.tag valid.text [(field.text, .list [])]) :=
                Or.inl ⟨by simp [Plan.good, validEq, fieldEq], by simp⟩
              simpa using auditFold nsd named scan distinct apart plainRow empty loop folded
  next => contradiction


private def appendChecks (file : File) (f : FnDecl) (p : Plan) (input : Name) : Bool :=
  match f.steps, KeyedUniqueness.appendedRow f.returnValue p.scan.allowed with
  | [.bind binding _ (.call scanner [.path rows [], .path candidate []])], some (.path added []) =>
    scanner.text == p.scan.scanner.name.text && rows.text == input.text && added.text == candidate.text &&
      binding.text != candidate.text && f.params.any (·.name.text == candidate.text) &&
      (choiceOf? file p.scan.itemType candidate.text).isNone &&
      KeyedUniqueness.selectsAppend file f input.text p.scan.allowed
  | _, _ => false

private theorem boundParameter {params : List ParamDecl} {args : List Result} {name : String}
    (arity : params.length = args.length) (present : params.any (·.name.text == name) = true) :
    ∃ value, (bindParams params args).lookup name = some value := by
  induction params generalizing args with
  | nil => simp at present
  | cons parameter ps ih =>
    cases args with
    | nil => simp at arity
    | cons value rest =>
      simp only [List.length_cons, Nat.succ.injEq] at arity
      simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at present
      rcases present with same | present
      · exact ⟨value, by simp [bindParams, same]⟩
      · by_cases same : name = parameter.name.text
        · exact ⟨value, by simp [bindParams, same]⟩
        · obtain ⟨bound, lookup⟩ := ih arity present
          exact ⟨bound, by simp [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr same, lookup]⟩

private theorem shapedArity {file : File} {args : List Result} {params : List ParamDecl} :
    ShapeArgs file args params → params.length = args.length
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ (shapedArity tail)

private theorem evaluatedArity {file : File} {env : Env} {values : List Value} {types : List String}
    {args : List Result} : SourceEvaluatesArgs file true env values types args → types.length = args.length
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ (evaluatedArity tail)

private theorem appendVerified {file : File} {f : FnDecl} {p : Plan} {input : Name}
    {args older : List Result} {result : Result} (nsd : NoStoredDefinedOps file)
    (scan : fromScanner file p.scan.scanner = some p.scan)
    (named : file.fnNamed? p.scan.scanner.name.text = some p.scan.scanner)
    (arity : f.params.length = args.length) (resultType : f.result.text = p.scan.listType)
    (read : (bindParams f.params args).lookup input.text = some (.list older))
    (valid : older.Pairwise (p.scan.rel file)) (checked : appendChecks file f p input = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text result) :
    ∃ rows, result = .list rows ∧ rows.Pairwise (p.scan.rel file) := by
  obtain ⟨_, params, listed, _, distinct⟩ := CompatibilityScan.signature scan
  unfold appendChecks at checked
  split at checked
  next binding decisionType scanner rowsName candidate added steps appended =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at checked
    obtain ⟨scannerEq, rowsEq, addedEq, binderApart, isParam, plainCandidate, selected⟩ := checked
    rcases KeyedUniqueness.selectsAppend_sound selected read run with unchanged | grew
    · exact ⟨older, unchanged, valid⟩
    · obtain ⟨decision, declType, name, fields, rowValue, rowType, row, written, decided,
        rowWritten, rowListed, evaluated, value⟩ := grew
      rw [steps] at written
      simp only [List.cons.injEq, StepOf.bind.injEq, and_true] at written
      obtain ⟨rfl, rfl, rfl⟩ := written
      rw [appended] at rowWritten
      cases rowWritten
      have found : file.fnNamed? scanner.text = some p.scan.scanner := by simpa [scannerEq] using named
      obtain ⟨xs, proposed, tx, ty, types, rowsRun, candidateRun, body⟩ := callTwo found decided
      rw [params] at types
      have txEq := (List.cons.inj types).1
      have tyEq := (List.cons.inj (List.cons.inj types).2).1
      have listValue := KeyedUniqueness.boundPath
        (type := tx) (txEq ▸ list_no_choice listed _) (rowsEq.symm ▸ read) rowsRun
      have evaluatedListType := Option.some.inj (listed.symm.trans (resultType ▸ rowListed))
      obtain ⟨arg, keyRead⟩ := boundParameter arity isParam
      have candidateValue := KeyedUniqueness.boundPath (tyEq ▸ plainCandidate) keyRead candidateRun
      have appendedRead : List.lookup added.text
          ((binding.text, .tag p.scan.allowed fields) :: bindParams f.params args) = some arg := by
        simp [List.lookup_cons, addedEq, beq_eq_false_iff_ne.mpr (Ne.symm binderApart), keyRead]
      have appendedValue := KeyedUniqueness.boundPath
        (by simpa [← evaluatedListType, addedEq] using plainCandidate) appendedRead evaluated
      rw [listValue, candidateValue] at body
      obtain ⟨ok, tag, compatible⟩ := fromScanner_sound scan nsd body
      have accepted : ok = true := by
        cases ok
        · exact False.elim (distinct (Result.tag.inj tag).1)
        · rfl
      have everyone := compatible.mp accepted
      exact ⟨appendItem older row, value, append_preserves valid (by simpa [appendedValue] using everyone)⟩
  next => contradiction

private structure Goal where
  input : Name
  inputParts : List Name
  resultParts : List Name
  predicate : FnDecl
  plan : Plan

private def goalFor (file : File) (f : FnDecl) (c : Claim) : Option Goal :=
  match c.each, c.given, c.holds with
  | none, some (.compare (.call before [.path input inputParts]) .eq (.path tag [])),
      .compare (.call after [.path result resultParts]) .eq (.path tagAfter []) => do
    let predicate ← file.fnNamed? before.text
    let plan ← fromPredicate file predicate
    let param ← f.params.find? (·.name.text == input.text)
    if before.text == after.text && result.text == "result" && input.text != "result" &&
        tag.text == tagAfter.text && tag.text == plan.valid && tag.text != "result" &&
        !f.params.any (·.name.text == tag.text) &&
        followParts file param.type.text inputParts == some plan.scan.listType &&
        followParts file f.result.text resultParts == some plan.scan.listType then
      some ⟨input, inputParts, resultParts, predicate, plan⟩
    else none
  | _, _, _ => none

private def directChecks (file : File) (f : FnDecl) (g : Goal) : Bool :=
  g.inputParts.isEmpty && g.resultParts.isEmpty && f.result.text == g.plan.scan.listType &&
    ((KeyedUniqueness.filterInput file f).any (·.text == g.input.text) ||
      appendChecks file f g.plan g.input)

private theorem preservesDirect {file : File} {f : FnDecl} {g : Goal} {args older : List Result} {r : Result}
    (nsd : NoStoredDefinedOps file) (scan : fromScanner file g.plan.scan.scanner = some g.plan.scan)
    (scanner : file.fnNamed? g.plan.scan.scanner.name.text = some g.plan.scan.scanner)
    (arity : f.params.length = args.length) (initial : (bindParams f.params args).lookup g.input.text = some (.list older))
    (valid : older.Pairwise (g.plan.scan.rel file)) (checked : directChecks file f g = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ rows, r = .list rows ∧ rows.Pairwise (g.plan.scan.rel file) := by
  simp only [directChecks, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_assoc] at checked
  obtain ⟨_, _, resultType, filtered | appended⟩ := checked
  · obtain ⟨root, filter, rootEq⟩ := (Option.any_eq_true ..).mp filtered
    obtain ⟨rows, actual, kept⟩ := KeyedUniqueness.filterInput_sound filter
      ((beq_iff_eq.mp rootEq).symm ▸ initial) run
    exact ⟨rows, actual, remove_preserves valid kept⟩
  · exact appendVerified nsd scan scanner arity resultType initial valid appended run


private theorem goalFor_predicate {file : File} {f : FnDecl} {c : Claim} {g : Goal}
    (parsed : goalFor file f c = some g) :
    file.fnNamed? g.predicate.name.text = some g.predicate ∧ fromPredicate file g.predicate = some g.plan := by
  unfold goalFor at parsed
  split at parsed
  next before input inputParts tag after result resultParts tagAfter each given holds =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨predicate, named, plan, proof, param, found, yes⟩ := parsed
    split at yes <;> try contradiction
    cases yes
    have matchName : (predicate.name.text == before.text) = true := by
      unfold File.fnNamed? at named
      exact List.find?_some (p := fun declaration : FnDecl => declaration.name.text == before.text) named
    have same := beq_iff_eq.mp matchName
    exact ⟨same.symm ▸ named, proof⟩
  next => contradiction

private def directArgument (file : File) (p : Plan) (fn : Name) (written : List Value) : Option (Value × String) := do
  let f ← file.fnNamed? fn.text
  let contract ← f.claims.find? fun c =>
    (goalFor file f c).any fun g => g.predicate.name.text == p.predicate.name.text && directChecks file f g
  let g ← goalFor file f contract
  Relations.argumentFor g.input.text f.params (f.params.map (·.type.text)) written

private theorem directArgument_sound {file : File} {p : Plan} {fn : Name} {written : List Value}
    {arg : Value} {readType type : String} {env : Env} {result : Result}
    (nsd : NoStoredDefinedOps file)
    (predicate : file.fnNamed? p.predicate.name.text = some p.predicate)
    (recognized : fromPredicate file p.predicate = some p)
    (checked : directArgument file p fn written = some (arg, readType))
    (run : SourceEvaluates file true env (.call fn written) type result) :
    ∃ value, SourceEvaluates file true env arg readType value ∧
      ∀ older, value = .list older → older.Pairwise (p.scan.rel file) →
        ∃ rows, result = .list rows ∧ rows.Pairwise (p.scan.rel file) := by
  unfold directArgument at checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
  obtain ⟨f, named, c, inClaims, g, parsed, argument⟩ := checked
  have matching : (goalFor file f c).any
      (fun g => g.predicate.name.text == p.predicate.name.text && directChecks file f g) = true :=
    List.find?_some (p := fun clause : Claim => (goalFor file f clause).any
      (fun g => g.predicate.name.text == p.predicate.name.text && directChecks file f g)) inClaims
  obtain ⟨g', parsed', okay⟩ := (Option.any_eq_true ..).mp matching
  rw [parsed] at parsed'
  cases parsed'
  simp only [Bool.and_eq_true, beq_iff_eq] at okay
  obtain ⟨namedPredicate, plan⟩ := goalFor_predicate parsed
  rw [okay.1, predicate] at namedPredicate
  have samePredicate := Option.some.inj namedPredicate
  rw [← samePredicate, recognized] at plan
  have samePlan := Option.some.inj plan
  obtain ⟨_, scanner, scan⟩ := predicate_scan recognized
  cases run with
  | call found args body =>
    rw [named] at found
    cases found
    obtain ⟨value, seen, evaluated⟩ := Relations.argumentFor_sound args argument
    refine ⟨value, evaluated, ?_⟩
    intro older same good
    rw [same] at seen
    have arity := evaluatedArity args
    rw [List.length_map] at arity
    obtain ⟨rows, eq, preserved⟩ := preservesDirect nsd (samePlan ▸ scan)
      (samePlan ▸ scanner) arity seen (samePlan ▸ good) okay.2 body
    exact ⟨rows, eq, samePlan.symm ▸ preserved⟩

private abbrev PositionPath := RelationalGuards.Path

private def tracks (known : List PositionPath) (root : Name) (parts : List Name) : Bool :=
  decide ((⟨root.text, parts.map Name.text⟩ : PositionPath) ∈ known)

private def tracked (file : File) (p : Plan) (known : List PositionPath) (env : Env) : Prop :=
  ∀ path ∈ known, ∃ rows, path.read env = some (.list rows) ∧ rows.Pairwise (p.scan.rel file)

private def recordUpdate (name : Name) (proved : Bool) (known : List PositionPath) : List PositionPath :=
  (if proved then [⟨name.text, []⟩] else []) ++ known.filter (·.root != name.text)

private theorem recordUpdate_sound {file : File} {p : Plan} {name : Name} {value : Result} {env : Env}
    {known : List PositionPath} (held : tracked file p known env) {proved : Bool}
    (new : proved = true → ∃ rows, value = .list rows ∧ rows.Pairwise (p.scan.rel file)) :
    tracked file p (recordUpdate name proved known) ((name.text, value) :: env) := by
  intro path member
  rw [recordUpdate, List.mem_append, List.mem_filter] at member
  rcases member with included | ⟨prior, different⟩
  · cases proved
    · simp at included
    · have same := List.mem_singleton.mp included
      subst path
      obtain ⟨rows, same, valid⟩ := new rfl
      exact ⟨rows, by simp [RelationalGuards.Path.read, RelationalGuards.Path.names, Result.project, same], valid⟩
  · obtain ⟨rows, present, valid⟩ := held path prior
    exact ⟨rows, by
      simpa [RelationalGuards.Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp different)] using present,
      valid⟩

private def checksFlow (file : File) (p : Plan) :
    Nat → List PositionPath → (type : String) → (projection : List Name) → List Step → Value → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, known, type, projection, .bind name ty value :: rest, result =>
    checksFlow file p fuel (recordUpdate name (checksFlow file p fuel known ty.text [] [] value) known)
      type projection rest result
  | _ + 1, _, _, _, _ :: _, _ => false
  | fuel + 1, known, type, projection, [], value =>
    match value with
    | .path name parts => tracks known name (parts ++ projection) && (choiceOf? file type name.text).isNone
    | .parts fields _ =>
      match projection with
      | [] => false
      | field :: rest =>
        (fieldSite field fields (file.partTypes type)).any fun (child, ty) =>
          checksFlow file p fuel known ty rest [] child
    | .call name arguments =>
      projection.isEmpty &&
        (directArgument file p name arguments).any fun (source, ty) =>
          checksFlow file p fuel known ty [] [] source
    | .ifValue _ _ _ _ yes no _ =>
      checksFlow file p fuel known type projection (yes.steps.getD []) yes.result &&
        checksFlow file p fuel known type projection (no.steps.getD []) no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm => checksFlow file p fuel known type projection (arm.steps.getD []) arm.result
    | _ => false

private theorem checksFlow_sound {file : File} {p : Plan} {fuel : Nat} {known : List PositionPath}
    {type : String} {projection : List Name} {steps : List Step} {body : Value} {env : Env} {result : Result}
    (nsd : NoStoredDefinedOps file)
    (predicate : file.fnNamed? p.predicate.name.text = some p.predicate)
    (recognized : fromPredicate file p.predicate = some p)
    (held : tracked file p known env)
    (checked : checksFlow file p fuel known type projection steps body = true)
    (run : SourceEvaluatesBody file true env steps body type result) :
    ∃ rows, result.project projection = some (.list rows) ∧ rows.Pairwise (p.scan.rel file) := by
  induction fuel generalizing known type projection steps body env result with
  | zero => simp [checksFlow] at checked
  | succ fuel ih =>
    cases run with
    | bind evaluated rest =>
      simp only [checksFlow] at checked
      apply ih (recordUpdate_sound held ?_) checked rest
      intro yes
      obtain ⟨rows, exactList, good⟩ := ih held yes (.ret evaluated)
      exact ⟨rows, by simpa [Result.project] using exactList, good⟩
    | ret ev =>
      simp only [checksFlow] at checked
      split at checked
      next name parts =>
        simp only [tracks, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at checked
        obtain ⟨rows, read, valid⟩ := held _ checked.1
        exact ⟨rows, RelationalGuards.read_evaluated_path checked.2 read ev, valid⟩
      next fields pos =>
        cases projection with
        | nil => contradiction
        | cons field tail =>
          obtain ⟨⟨child, ty⟩, found, yes⟩ := (Option.any_eq_true ..).mp checked
          cases ev with
          | parts record =>
            obtain ⟨part, bound, evaluated⟩ := fieldSite_sound record found
            obtain ⟨rows, exactList, valid⟩ := ih held yes (.ret evaluated)
            exact ⟨rows, by simpa [Result.project, bound] using exactList, valid⟩
      next name arguments =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at checked
        obtain ⟨⟨source, ty⟩, found, yes⟩ := (Option.any_eq_true ..).mp checked.2
        obtain ⟨value, evaluated, transfers⟩ := directArgument_sound nsd predicate recognized found ev
        obtain ⟨older, incoming, good⟩ := ih held yes (.ret evaluated)
        obtain ⟨rows, output, compatible⟩ := transfers older (by simpa [Result.project] using incoming) good
        exact ⟨rows, by simp [checked.1, Result.project, output], compatible⟩
      next op left right operand yes no pos =>
        simp only [Bool.and_eq_true] at checked
        cases ev with
        | ifValue _ _ _ branch =>
          split at branch
          · exact ih held checked.1 branch
          · exact ih held checked.2 branch
      next subject arms pos =>
        simp only [List.all_eq_true] at checked
        cases ev with
        | matchLocal _ _ arm branch =>
          exact ih held (checked _ (List.mem_of_find?_eq_some arm)) branch
        | matchGlobal _ _ _ _ arm branch =>
          exact ih held (checked _ (List.mem_of_find?_eq_some arm)) branch
      next => contradiction

private def flowRule (g : Goal) : InvariantFold.Rule :=
  ⟨g.input.text, [g.inputParts.map Name.text], [g.resultParts.map Name.text]⟩

private def lookupRule (file : File) (p : Plan) (f : FnDecl) : Option InvariantFold.Rule :=
  f.claims.findSome? fun c => (goalFor file f c).bind fun g =>
    if g.predicate.name.text == p.predicate.name.text then some (flowRule g) else none

private def native (file : File) (f : FnDecl) (g : Goal) : Bool :=
  directChecks file f g ||
    checksFlow file g.plan 64 [⟨g.input.text, g.inputParts.map Name.text⟩]
      f.result.text g.resultParts f.steps f.returnValue

private def nativeRule (file : File) (p : Plan) (f : FnDecl) (r : InvariantFold.Rule) : Bool :=
  f.claims.any fun c => (goalFor file f c).any fun g =>
    g.predicate.name.text == p.predicate.name.text && flowRule g == r && native file f g

private def invariant (file : File) (p : Plan) : List (Option Result) → Prop
  | [some (.list rows)] => rows.Pairwise (p.scan.rel file)
  | _ => False

private theorem nativeRule_sound {file : File} {p : Plan}
    (nsd : NoStoredDefinedOps file)
    (named : file.fnNamed? p.predicate.name.text = some p.predicate)
    (recognized : fromPredicate file p.predicate = some p) :
    InvariantFold.ValidBase file (invariant file p) (lookupRule file p) (nativeRule file p) := by
  intro f rule args result root _ checked arity bound valid run
  obtain ⟨c, _, found⟩ := List.any_eq_true.mp checked
  obtain ⟨g, parsed, proof⟩ := (Option.any_eq_true ..).mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at proof
  obtain ⟨⟨samePredicate, sameRule⟩, proof⟩ := proof
  subst rule
  obtain ⟨namedPredicate, plan⟩ := goalFor_predicate parsed
  rw [samePredicate, named] at namedPredicate
  have predicateEq := Option.some.inj namedPredicate
  have planEq := Option.some.inj ((predicateEq ▸ plan).symm.trans recognized)
  change (bindParams f.params args).lookup g.input.text = some root at bound
  have projectedInvariant : invariant file p [root.project g.inputParts] := by
    change invariant file p (InvariantFold.read root ([g.inputParts].map (·.map Name.text))) at valid
    rw [InvariantFold.read_mapped] at valid
    simpa using valid
  have ⟨older, inputRead, before⟩ : ∃ rows, root.project g.inputParts = some (.list rows) ∧
      rows.Pairwise (p.scan.rel file) := by
    cases h : root.project g.inputParts with
    | none => simp [h, invariant] at projectedInvariant
    | some value =>
      cases value <;> simp_all [invariant]
  have resultInvariant : ∃ rows, result.project g.resultParts = some (.list rows) ∧ rows.Pairwise (p.scan.rel file) := by
    simp only [native, Bool.or_eq_true] at proof
    rcases proof with direct | flow
    · have ⟨inputs, outputs, _⟩ : g.inputParts = [] ∧ g.resultParts = [] ∧ True := by
        simp only [directChecks, Bool.and_eq_true, and_assoc, List.isEmpty_iff] at direct
        exact ⟨direct.1, direct.2.1, trivial⟩
      have rootEq : root = .list older := by simpa [inputs, Result.project] using inputRead
      obtain ⟨_, namedScan, scan⟩ := predicate_scan recognized
      obtain ⟨rows, eq, compatible⟩ := preservesDirect nsd (planEq.symm ▸ scan) (planEq.symm ▸ namedScan) arity
        (rootEq ▸ bound) (planEq.symm ▸ before) direct run
      exact ⟨rows, by simp [outputs, Result.project, eq], planEq ▸ compatible⟩
    · have initial : tracked file p [⟨g.input.text, g.inputParts.map Name.text⟩] (bindParams f.params args) := by
        intro path member
        simp at member
        subst path
        refine ⟨older, ?_, before⟩
        simp only [RelationalGuards.Path.read, RelationalGuards.Path.names, bound, Option.bind_some]
        exact (projectNames (by simp [Function.comp_def])).trans inputRead
      exact checksFlow_sound nsd named recognized initial (by simpa [planEq] using flow) run
  obtain ⟨rows, projected, holds⟩ := resultInvariant
  have namesRead : result.project (InvariantFold.names (g.resultParts.map Name.text)) = some (.list rows) :=
    (projectNames (by simp [InvariantFold.names, Function.comp_def])).trans projected
  simp [flowRule, InvariantFold.read, namesRead, invariant, holds]

def proves (file : File) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    native file f goal ||
      InvariantFold.verifies file (lookupRule file goal.plan) (nativeRule file goal.plan) f (flowRule goal)

/-- Both bounded predicate calls answer. As for other comparison-call
proofs, this is a premise about the evaluator's depth limit. -/
def Answers (file : File) (f : FnDecl) (c : Claim) (args : List Result) (r : Result) : Prop :=
  proves file f c = true →
    let env := ("result", r) :: bindParams f.params args
    (c.given.bind (conditionValue file env)).isSome = true ∧ (conditionValue file env c.holds).isSome = true

private theorem listShape {file : File} {type elem : String} {r : Result}
    (listed : file.listItem? type = some elem) (shape : HasShape file r type) :
    ∃ rows, r = .list rows := by
  obtain ⟨decl, item, nonEmpty, named, body, same⟩ := File.listItem_some listed
  cases shape with
  | list => exact ⟨_, rfl⟩
  | range found _ _ _ => cases decl; simp_all [File.rangeItem?]
  | number named' body' _ | decimal named' body' _ | text named' body' _ | parts named' body' _ | tag named' body' _ _ =>
    rw [named] at named'
    cases named'
    simp [body] at body'

private theorem callChecked {file : File} {predicate : FnDecl} {fn head : Name} {parts : List Name} {p : Plan}
    {env : List (String × Result)} {rows : List Result} {tag : Name}
    (nsd : NoStoredDefinedOps file) (parsed : fromPredicate file predicate = some p)
    (named : file.fnNamed? fn.text = some predicate) (read : (env.lookup head.text).bind (·.project parts) = some (.list rows))
    (tagName : tag.text = p.valid) (tagAbsent : env.lookup tag.text = none)
    (answered : (conditionValue file env (.compare (.call fn [.path head parts]) .eq (.path tag []))).isSome = true) :
    ∃ status, conditionValue file env (.compare (.call fn [.path head parts]) .eq (.path tag [])) = some status ∧
      (status = true ↔ rows.Pairwise (p.scan.rel file)) := by
  have tagRead : env.lookup p.valid = none := by simpa [tagName] using tagAbsent
  obtain ⟨_, _, scan⟩ := predicate_scan parsed
  obtain ⟨_, _, listType, _, _⟩ := CompatibilityScan.signature scan
  obtain ⟨params, distinct⟩ := predicate_signature parsed
  generalize callValue : evalSourceValue file true claimFuel env (.call fn [.path head parts]) "" = output at answered ⊢
  have statement : claimValue file env (.call fn [.path head parts]) = output.map ClaimValue.ofResult := by simp [claimValue, callValue]
  cases output with
  | none => simp [conditionValue, statement] at answered
  | some output =>
    have call := evalSourceValue_sound file true claimFuel env _ _ _ callValue
    cases call with
    | call found args evaluated =>
      rw [named] at found
      cases found
      rw [params] at args
      cases args with
      | cons input more =>
        cases more
        have known : (RelationalGuards.Path.mk head.text ((parts ++ []).map Name.text)).read env = some (.list rows) := by
          obtain ⟨base, bound, projected⟩ := Option.bind_eq_some_iff.mp read
          simp only [RelationalGuards.Path.read, RelationalGuards.Path.names, List.append_nil, bound, Option.bind_some]
          exact (projectNames (by simp [Function.comp_def])).trans projected
        have actual := RelationalGuards.read_evaluated_path (suffix := []) (list_no_choice listType _) known input
        simp only [Result.project, Option.some.injEq] at actual
        rw [actual] at evaluated
        have audit := predicate_sound parsed nsd evaluated
        rcases audit with ⟨status, valid⟩ | ⟨status, invalid⟩
        · exact ⟨true, by simp [conditionValue, statement, status, Plan.good, claimValue, tagRead, tagName, ClaimValue.ofResult,
            compareClaim], by simp [valid]⟩
        · exact ⟨false, by simp [conditionValue, statement, status, Plan.bad, claimValue, tagRead, tagName, ClaimValue.ofResult,
            compareClaim, Ne.symm distinct], by simp [invalid]⟩

theorem proves_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {r : Result}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (answers : Answers file f c args r)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (checked : proves file f c = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    c.each = none ∧ expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  have answered := answers checked
  obtain ⟨goal, parsed, proof⟩ := (Option.any_eq_true ..).mp checked
  have ⟨namedSelf, recognized⟩ := goalFor_predicate parsed
  unfold goalFor at parsed
  split at parsed
  next before input inputParts tag after result resultParts tagAfter each given holds =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨predicate, named, plan, parsed, param, found, checkedGoal⟩ := parsed
    split at checkedGoal <;> try contradiction
    rename_i conditions
    cases checkedGoal
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at conditions
    obtain ⟨sameFn, resultName, notInput, sameTag, tagName, notTag, absent, inputType, resultType⟩ := conditions
    obtain ⟨samePredicate, scanner, scan⟩ := predicate_scan parsed
    obtain ⟨_, _, listed, _, _⟩ := CompatibilityScan.signature scan
    obtain ⟨value, initial, inputShape⟩ := shapedParameter shapes found
    obtain ⟨projected, readInput, projectedShape⟩ :=
      project_shape file listOK inputParts value param.type.text plan.scan.listType inputShape inputType
    obtain ⟨projectedOut, readOutput, outputShape⟩ :=
      project_shape file listOK resultParts r f.result.text plan.scan.listType shape resultType
    obtain ⟨older, rfl⟩ := listShape listed projectedShape
    obtain ⟨updated, rfl⟩ := listShape listed outputShape
    let env : Env := ("result", r) :: bindParams f.params args
    have inputRead : (env.lookup input.text).bind (·.project inputParts) = some (.list older) := by
      simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr notInput, initial, readInput]
    have resultRead : (env.lookup result.text).bind (·.project resultParts) = some (.list updated) := by
      simp [env, resultName, readOutput]
    have tagRead : env.lookup tag.text = none := by
      simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr notTag, absentInput _ _ _ absent]
    have otherTag : env.lookup tagAfter.text = none := by simpa [← sameTag] using tagRead
    obtain ⟨prior, beforeValue, beforeMeaning⟩ := callChecked nsd parsed named inputRead tagName tagRead
      (by simpa [given, env] using answered.1)
    obtain ⟨post, afterValue, afterMeaning⟩ := callChecked nsd parsed (sameFn ▸ named) resultRead
      (sameTag.symm ▸ tagName) otherTag (by simpa [holds, env] using answered.2)
    refine ⟨each, ?_⟩
    cases prior
    · simp [expressionTrue, env, given, holds, beforeValue, afterValue]
    · have valid := beforeMeaning.mp rfl
      simp only [native, Bool.or_eq_true] at proof
      have kept : updated.Pairwise (plan.scan.rel file) := by
        rcases proof with (direct | flow) | modular
        · have ⟨inputEmpty, resultEmpty, _⟩ : inputParts = [] ∧ resultParts = [] ∧ True := by
            simp only [directChecks, Bool.and_eq_true, and_assoc, List.isEmpty_iff] at direct
            exact ⟨direct.1, direct.2.1, trivial⟩
          subst inputParts
          subst resultParts
          simp [Result.project] at readInput readOutput
          rw [readInput] at initial
          obtain ⟨rows, actual, good⟩ := preservesDirect nsd scan scanner (shapedArity shapes) initial valid direct run
          rw [actual] at readOutput
          cases readOutput
          exact good
        · have initialGood : tracked file plan [⟨input.text, inputParts.map Name.text⟩] (bindParams f.params args) := by
            intro path member
            simp at member
            subst path
            refine ⟨older, ?_, valid⟩
            simp only [RelationalGuards.Path.read, RelationalGuards.Path.names, initial, Option.bind_some]
            exact (projectNames (by simp [Function.comp_def])).trans readInput
          have self : file.fnNamed? plan.predicate.name.text = some plan.predicate := by
            simpa [samePredicate] using namedSelf
          have recognizedSelf : fromPredicate file plan.predicate = some plan := by
            simpa [samePredicate] using recognized
          obtain ⟨rows, actual, good⟩ := checksFlow_sound nsd self recognizedSelf initialGood flow run
          rw [actual] at readOutput
          cases readOutput
          exact good
        · have inRead : value.project (InvariantFold.names (inputParts.map Name.text)) = some (.list older) :=
            (projectNames (by simp [InvariantFold.names, Function.comp_def])).trans readInput
          have outRead : r.project (InvariantFold.names (resultParts.map Name.text)) = some (.list updated) :=
            (projectNames (by simp [InvariantFold.names, Function.comp_def])).trans readOutput
          have inputKey : invariant file plan (InvariantFold.read value (flowRule
              ⟨input, inputParts, resultParts, predicate, plan⟩).before) := by
            simp [flowRule, InvariantFold.read, inRead, invariant, valid]
          have self : file.fnNamed? plan.predicate.name.text = some plan.predicate := by
            simpa [samePredicate] using namedSelf
          have recognizedSelf : fromPredicate file plan.predicate = some plan := by
            simpa [samePredicate] using recognized
          have transport := InvariantFold.verifies_sound (nativeRule_sound nsd self recognizedSelf)
            modular initial inputKey run
          simpa [flowRule, InvariantFold.read, outRead, invariant] using transport
      simp [expressionTrue, env, given, holds, beforeValue, afterValue, afterMeaning.mpr kept]
  next => contradiction

end Buttermilk.Verification.PairwiseClaim
