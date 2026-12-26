import Buttermilk.ProjectedValue
import Buttermilk.KeyedUniqueness
import Buttermilk.Determinism

/-! Verify an ordered key report obtained by skipping an input prefix. -/

namespace Buttermilk.Verification.SuffixReport

private def literal (value : Value) (n : Int) : Bool :=
  match value with
  | .number text _ => text.toSlice.toInt? == some n
  | _ => false

private theorem literal_value {file : File} {env : List (String × Result)} {value : Value}
    {type : String} {n : Int} {result : Result}
    (written : literal value n = true) (run : SourceEvaluates file true env value type result) :
    result = .number n := by
  unfold literal at written
  split at written
  next text _ =>
    cases run
    simp [String.toInt!, String.Slice.toInt!, beq_iff_eq.mp written]
  next => contradiction

private def pathIs (value : Value) (name : String) (parts : List String) : Bool :=
  match value with
  | .path root suffix => root.text == name && suffix.map Name.text == parts
  | _ => false

private theorem pathIs_read {file : File} {env : List (String × Result)} {value : Value} {name type : String}
    {parts : List Name} {base result : Result} (checked : pathIs value name (parts.map Name.text) = true)
    (lookup : env.lookup name = some base)
    (plain : parts = [] → choiceOf? file type name = none)
    (run : SourceEvaluates file true env value type result) : base.project parts = some result := by
  unfold pathIs at checked
  split at checked
  next root suffix =>
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨same, positions⟩ := checked
    cases run with
    | tagAlone tag =>
      have none := plain (List.map_eq_nil_iff.mp positions.symm)
      rw [same, none] at tag
      contradiction
    | param _ bound read _ =>
      rw [same, lookup] at bound
      cases bound
      exact (projectNames positions.symm).trans read
    | value _ absent _ _ _ _ =>
      rw [same, lookup] at absent
      contradiction
  next => contradiction

private def numberType (file : File) (type : String) : Bool :=
  (file.typeNamed? type).any (fun decl =>
    match decl.body with
    | .stored repr => repr.text == "int"
    | _ => false) && !(file.isLong type)

private def arithmetic (value : Value) (op : Op) (root : String) (parts : List String) (one : Int) : Bool :=
  match value with
  | .binary operation left right =>
    operation.op == op && pathIs left root parts && literal right one
  | _ => false

private theorem arithmetic_value {file : File} {env : List (String × Result)}
    {value : Value} {op : Op} {name type : String} {parts : List Name}
    {base r : Result} {number operand : Int}
    (nsd : NoStoredDefinedOps file)
    (typed : numberType file type = true)
    (checked : arithmetic value op name (parts.map Name.text) operand = true)
    (lookup : env.lookup name = some base)
    (read : base.project parts = some (.number number))
    (plain : parts = [] → choiceOf? file type name = none)
    (run : SourceEvaluates file true env value type r) :
    r = .number (op.arithmetic false number operand) := by
  unfold arithmetic at checked
  split at checked
  next symbol left right =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
    obtain ⟨operation, leftPath, rightLit⟩ := checked
    simp only [numberType, Bool.and_eq_true, Bool.not_eq_true'] at typed
    cases run with
    | primitive _ _ leftRun rightRun _ =>
      have computed := pathIs_read leftPath lookup plain leftRun
      rw [read, Option.some.injEq, Result.number.injEq] at computed
      have right := Result.number.inj (literal_value rightLit rightRun)
      simp [operation, right, ← computed, typed.2]
    | unwrapped _ _ absent _ _ _ _ =>
      simp [absent] at typed
    | defined found _ _ _ =>
      obtain ⟨decl, named, stored⟩ := (Option.any_eq_true ..).mp typed.1
      split at stored
      next repr body => exact (nsd _ _ _ _ _ found named body).elim
      next => contradiction
  next => contradiction

private def prefixCount (file : File) (type : String) (value : Value) (input : String) : Bool :=
  match value with
  | .forValue row (.path before []) collection total initial body _ =>
    before.text == input && row.text != total.text &&
    (choiceOf? file collection before.text).isNone && (choiceOf? file type total.text).isNone &&
    numberType file type && literal initial 0 &&
    (body.steps.getD []).isEmpty && arithmetic body.result .plus total.text [] 1
  | _ => false

private theorem count_value {file : File} {env : List (String × Result)} {type : String}
    {value : Value} {before : List Result} {result : Result} {source : String}
    (nsd : NoStoredDefinedOps file) (checked : prefixCount file type value source = true)
    (collection : env.lookup source = some (.list before))
    (run : SourceEvaluates file true env value type result) :
    result = .number before.length := by
  unfold prefixCount at checked
  split at checked
  next row input ty total initial body pos =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne,
      Option.isNone_iff_eq_none, List.isEmpty_iff] at checked
    obtain ⟨inputName, _, inputPlain, plain, typed, zero, empty, step⟩ := checked
    cases run with
    | forValue _ collectionRun cursor initialRun folded =>
      have source := KeyedUniqueness.boundPath inputPlain (inputName.symm ▸ collection) collectionRun
      cases source
      simp only [ForCursor.ofResult, Option.some.injEq] at cursor
      subst_vars
      have begins := literal_value zero initialRun
      rw [begins] at folded
      have loop : ∀ {rows : List Result} {count : Int} {r},
          SourceEvaluatesFor file true env row.text total.text body type (.items rows) (.number count) r →
          r = .number (count + rows.length) := by
        intro rows
        induction rows with
        | nil =>
          intro count r folded
          cases folded with
          | done => simp
          | next advance => simp [ForCursor.advance] at advance
        | cons current rest ih =>
          intro count r folded
          cases folded with
          | done advance => simp [ForCursor.advance] at advance
          | next advance turn remaining =>
            simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
            obtain ⟨rfl, rfl⟩ := advance
            rw [empty] at turn
            cases turn with
            | ret evaluated =>
              have added := arithmetic_value (parts := []) (base := .number count) nsd typed step
                (by simp) (by rfl)
                (fun _ => plain) evaluated
              simp [Op.arithmetic] at added
              rw [added] at remaining
              have ex := ih remaining
              rw [ex]
              congr 1
              simp
              omega
      simpa using loop folded
  next => contradiction


private structure Layout where
  skip : Name
  ids : Name
  key : Name

private def reportState (layout : Layout) (state : Result) (skip : Nat) (ids : List Result) : Prop :=
  state.project [layout.skip] = some (.number skip) ∧ state.project [layout.ids] = some (.list ids)

private def checksField (file : File) (type : String) (value : Value) (field : List Name)
    (check : String → Value → Bool) : Bool :=
  (ProjectedValue.site file field type value).any fun s => s.remaining.isEmpty && check s.type s.value

private theorem fieldRun {file : File} {type : String} {value : Value} {field : List Name}
    {check : String → Value → Bool} {env : List (String × Result)} {result : Result}
    (checked : checksField file type value field check = true)
    (run : SourceEvaluates file true env value type result) :
    ∃ ty expr computed, check ty expr = true ∧ SourceEvaluates file true env expr ty computed ∧
      result.project field = some computed := by
  obtain ⟨site, found, good⟩ := (Option.any_eq_true ..).mp checked
  simp only [Bool.and_eq_true, List.isEmpty_iff] at good
  obtain ⟨part, ev, projected⟩ := ProjectedValue.site_sound found run
  exact ⟨site.type, site.value, part, good.2, ev, by simpa [good.1, Result.project] using projected⟩

private def listAppendOf (layout : Layout) (value : Value) (build booking : String) : Bool :=
  match value with
  | .listAppend receiver row _ _ => pathIs receiver build [layout.ids.text] && pathIs row booking [layout.key.text]
  | _ => false

private theorem reportAppend {file : File} {env : List (String × Result)} {type : String}
    {value : Value} {state row output : Result} {ids : List Result} {layout : Layout} {build booking : String}
    (verified : listAppendOf layout value build booking = true)
    (buildRead : env.lookup build = some state) (bookingRead : env.lookup booking = some row)
    (previous : state.project [layout.ids] = some (.list ids))
    (run : SourceEvaluates file true env value type output) :
    ∃ key, output = .list (appendItem ids key) ∧ row.project [layout.key] = some key := by
  unfold listAppendOf at verified
  split at verified
  next target item method receiver =>
    simp only [Bool.and_eq_true] at verified
    cases run with
    | listAppend _ old key _ =>
      have readOld := pathIs_read (parts := [layout.ids]) verified.1 buildRead (by simp) old
      rw [previous, Option.some.injEq, Result.list.injEq] at readOld
      exact ⟨_, by rw [readOld], pathIs_read (parts := [layout.key]) verified.2 bookingRead (by simp) key⟩
  next => contradiction

private def suffixTurn (file : File) (layout : Layout) (type : String) (value : Value) (build booking : String) : Bool :=
  match value with
  | .ifValue op left right _ positive exhausted _ =>
    op.op == .less && literal left 0 && pathIs right build [layout.skip.text] &&
    (positive.steps.getD []).isEmpty && (exhausted.steps.getD []).isEmpty &&
    checksField file type positive.result [layout.skip] (fun ty expr =>
      numberType file ty && arithmetic expr .minus build [layout.skip.text] 1) &&
    checksField file type positive.result [layout.ids] (fun _ expr => pathIs expr build [layout.ids.text]) &&
    checksField file type exhausted.result [layout.skip] (fun _ expr => pathIs expr build [layout.skip.text]) &&
    checksField file type exhausted.result [layout.ids] (fun _ expr => listAppendOf layout expr build booking)
  | _ => false

private theorem suffixTurn_value {file : File} {env : List (String × Result)} {ty : String}
    {value : Value} {state row output : Result} {skip : Nat} {ids : List Result}
    {layout : Layout} {build booking : String}
    (ops : NoStoredDefinedOps file) (checked : suffixTurn file layout ty value build booking = true)
    (buildRead : env.lookup build = some state) (bookingRead : env.lookup booking = some row)
    (previous : reportState layout state skip ids)
    (run : SourceEvaluates file true env value ty output) :
    match skip with
    | 0 => ∃ key, reportState layout output 0 (appendItem ids key) ∧ row.project [layout.key] = some key
    | n + 1 => reportState layout output n ids := by
  unfold suffixTurn at checked
  split at checked
  next op left right operand positive exhausted pos =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, List.isEmpty_iff] at checked
    obtain ⟨opKind, leftCheck, rightCheck, posEmpty, exhaustedEmpty, decrement, keepIds, keepSkip, append⟩ := checked
    cases run with
    | ifValue _ leftRun rightRun chosen =>
      have zero := literal_value leftCheck leftRun
      have number := pathIs_read (parts := [layout.skip]) rightCheck buildRead (by simp) rightRun
      rw [previous.1, Option.some.injEq] at number
      cases skip with
      | zero =>
        simp [zero, ← number, opKind, Op.test, exhaustedEmpty] at chosen
        cases chosen with
        | ret evaluated =>
          obtain ⟨_, _, count, tested, counted, sameCount⟩ := fieldRun keepSkip evaluated
          obtain ⟨_, _, result, listTest, listed, sameIds⟩ := fieldRun append evaluated
          have prior := pathIs_read (parts := [layout.skip]) tested buildRead (by simp) counted
          obtain ⟨key, added, projected⟩ := reportAppend listTest buildRead bookingRead previous.2 listed
          rw [← sameCount] at prior
          exact ⟨key, ⟨prior.symm.trans previous.1, sameIds.trans (congrArg some added)⟩, projected⟩
      | succ n =>
        simp [zero, ← number, opKind, Op.test, posEmpty] at chosen
        cases chosen with
        | ret evaluated =>
          obtain ⟨_, _, count, tested, counted, countAt⟩ := fieldRun decrement evaluated
          obtain ⟨_, _, rest, listTest, listed, restAt⟩ := fieldRun keepIds evaluated
          simp only [Bool.and_eq_true] at tested
          have dec := arithmetic_value (parts := [layout.skip]) ops tested.1 tested.2 buildRead
            previous.1 (by simp) counted
          have same := pathIs_read (parts := [layout.ids]) listTest buildRead (by simp) listed
          refine ⟨?_, restAt.trans (same.symm.trans previous.2)⟩
          simpa [dec, Op.arithmetic] using countAt
  next => contradiction

private theorem suffixLoop {file : File} {env : List (String × Result)}
    {item accumulator : Name} {body : ConditionalBranch Value} {type : String} {layout : Layout}
    (ops : NoStoredDefinedOps file)
    (apart : item.text ≠ accumulator.text)
    (empty : body.steps.getD [] = [])
    (turn : suffixTurn file layout type body.result accumulator.text item.text = true)
    {rows : List Result} {state final : Result} {skip : Nat} {ids : List Result}
    (initial : reportState layout state skip ids)
    (run : SourceEvaluatesFor file true env item.text accumulator.text body type (.items rows) state final) :
    ∃ reported, final.project [layout.ids] = some (.list reported) ∧
      reported.map some = ids.map some ++ (rows.drop skip).map (·.project [layout.key]) := by
  induction rows generalizing state skip ids with
  | nil =>
    cases run with
    | done => exact ⟨ids, initial.2, by simp⟩
    | next advance => simp [ForCursor.advance] at advance
  | cons row rows ih =>
    cases run with
    | done advance => simp [ForCursor.advance] at advance
    | next advance bodyRun rest =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
      obtain ⟨rfl, rfl⟩ := advance
      rw [empty] at bodyRun
      cases bodyRun with
      | ret evaluated =>
        have moved := suffixTurn_value (row := row) ops turn (by simp)
          (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart]) initial evaluated
        cases skip with
        | zero =>
          obtain ⟨key, selected, read⟩ := moved
          obtain ⟨reported, result, count⟩ := ih selected rest
          exact ⟨reported, result, by simpa [appendItem, read, List.append_assoc] using count⟩
        | succ n =>
          obtain ⟨reported, result, count⟩ := ih moved rest
          exact ⟨reported, result, by simpa using count⟩

private def emptyList (value : Value) : Bool :=
  match value with
  | .list [] _ => true
  | _ => false

private theorem emptyList_value {file : File} {env : List (String × Result)} {type : String}
    {value : Value} {result : Result} (checked : emptyList value = true)
    (run : SourceEvaluates file true env value type result) : result = .list [] := by
  unfold emptyList at checked
  split at checked
  next pos =>
    cases run with
    | list evaluated => cases evaluated; rfl
  next => contradiction

private def suffixIds (file : File) (layout : Layout) (type : String) (value : Value) (source prefixName : String) : Bool :=
  match value with
  | .forValue item (.path after []) collection accumulator initial body _ =>
    item.text != accumulator.text && after.text == source &&
    (choiceOf? file collection after.text).isNone &&
    checksField file type initial [layout.skip] (fun ty v =>
      (choiceOf? file ty prefixName).isNone && pathIs v prefixName []) &&
    checksField file type initial [layout.ids] (fun _ v => emptyList v) &&
    (body.steps.getD []).isEmpty && suffixTurn file layout type body.result accumulator.text item.text
  | _ => false

private theorem suffixIds_value {file : File} {env : List (String × Result)} {type : String}
    {value : Value} {after : List Result} {skip : Nat} {r : Result} {layout : Layout} {source prefixName : String}
    (ops : NoStoredDefinedOps file)
    (afterLookup : env.lookup source = some (.list after))
    (prefixCountValue : env.lookup prefixName = some (.number skip))
    (checked : suffixIds file layout type value source prefixName = true)
    (run : SourceEvaluates file true env value type r) :
    ∃ reported, r.project [layout.ids] = some (.list reported) ∧
      reported.map some = (after.drop skip).map (·.project [layout.key]) := by
  unfold suffixIds at checked
  split at checked
  next item afterName collection acc initial body pos =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none, List.isEmpty_iff] at checked
    obtain ⟨apart, inputName, plain, initSkip, initIds, empty, turn⟩ := checked
    cases run with
    | forValue _ input cursor seed folded =>
      have fromAfter := KeyedUniqueness.boundPath plain (inputName.symm ▸ afterLookup) input
      rw [fromAfter, ForCursor.ofResult, Option.some.injEq] at cursor
      subst_vars
      obtain ⟨_, _, skipValue, tested, evaluated, skipAt⟩ := fieldRun initSkip seed
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at tested
      have startsAt := pathIs_read (parts := []) tested.2 prefixCountValue (fun _ => tested.1) evaluated
      obtain ⟨_, _, initialIds, emptyList, listed, idsAt⟩ := fieldRun initIds seed
      have startsEmpty := emptyList_value emptyList listed
      have initialState : reportState layout _ skip [] := ⟨by simpa [Result.project] using skipAt.trans startsAt.symm,
        idsAt.trans (congrArg some startsEmpty)⟩
      obtain ⟨reported, computed, ids⟩ := suffixLoop ops apart empty turn initialState folded
      exact ⟨reported, computed, by simpa using ids⟩
  next => contradiction

private def inferLayout (f : FnDecl) (key : Name) : Option Layout := do
  let [_, .bind _ _ (.forValue _ _ _ _ _ body _)] := f.steps | none
  let .ifValue _ _ (.path _ [skip]) _ _ _ _ := body.result | none
  let .path _ [ids] := f.returnValue | none
  some ⟨skip, ids, key⟩

private def checksWith (file : File) (f : FnDecl) (layout : Layout) : Bool :=
  match f.params, f.steps with
  | [before, after], [.bind pref countType count, .bind report reportType collect] =>
    before.name.text != after.name.text && pref.text != after.name.text &&
    prefixCount file countType.text count before.name.text &&
    suffixIds file layout reportType.text collect after.name.text pref.text &&
    pathIs f.returnValue report.text [layout.ids.text]
  | _, _ => false

def checks (file : File) (f : FnDecl) (key : Name) : Bool :=
  (inferLayout f key).any (checksWith file f)

private theorem layoutKey {f : FnDecl} {key : Name} {layout : Layout}
    (found : inferLayout f key = some layout) : layout.key = key := by
  unfold inferLayout at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  cases found
  rfl

/-- An accepted report returns the keys of the suffix in their source order. -/
theorem checks_sound {file : File} {f : FnDecl} {key : Name} {before after : List Result} {r : Result}
    (checked : checks file f key = true) (ops : NoStoredDefinedOps file)
    (run : SourceEvaluatesBody file true (bindParams f.params [.list before, .list after])
      f.steps f.returnValue f.result.text r) :
    ∃ reported, r = .list reported ∧
      reported.map some = (after.drop before.length).map (·.project [key]) := by
  obtain ⟨layout, inferred, checked⟩ := (Option.any_eq_true ..).mp checked
  unfold checksWith at checked
  split at checked
  next pBefore pAfter pref countType count report reportType collect params steps =>
    simp only [Bool.and_eq_true, and_assoc, bne_iff_ne] at checked
    obtain ⟨distinct, fresh, prefixChecked, collectChecked, returnChecked⟩ := checked
    rw [steps, params] at run
    simp only [bindParams] at run
    cases run with
    | bind countRun rest =>
      have counted := count_value ops prefixChecked (before := before) (by simp) countRun
      cases rest with
      | bind collectRun finish =>
        obtain ⟨reported, reportIds, exactly⟩ := suffixIds_value ops (after := after) (skip := before.length)
          (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr fresh.symm, beq_eq_false_iff_ne.mpr distinct.symm])
          (by simp [counted]) collectChecked collectRun
        cases finish with
        | ret evaluated =>
          have returned := pathIs_read (parts := [layout.ids]) returnChecked
            (by simp <;> rfl) (by simp) evaluated
          exact ⟨reported, Option.some.inj (returned.symm.trans reportIds), layoutKey inferred ▸ exactly⟩
  next => contradiction

end Buttermilk.Verification.SuffixReport
