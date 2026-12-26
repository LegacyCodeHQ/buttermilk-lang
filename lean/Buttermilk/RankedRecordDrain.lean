import Buttermilk.ProjectedValue
import Buttermilk.ProjectedAppend
import Buttermilk.TransferFrame
import Buttermilk.RankedListDrain
import Buttermilk.ChoiceKeyOrigin
import Buttermilk.KeyedErasure
import Buttermilk.FoldExhaustion
import Buttermilk.CompatibilityScan
import Buttermilk.ClaimValue

/-! Use a list projected from a phased accumulator as the fold's rank. -/

namespace Buttermilk.Verification.RankedRecordDrain

open RelationalGuards (Path pathOf read_bound_path)
open ProjectedValue (site copiedPath)
abbrev Env := List (String × Result)

structure Plan where
  state : Name
  selector : Name
  arguments : List Path
  rank : Path
  phase : Name
  active : Name
  finished : Name
  missed : Name

def reads (paths : List Path) (env : Env) : Option (List Result) :=
  match paths with
  | [] => some []
  | path :: rest => (path.read env).bind fun value => (reads rest env).map (value :: ·)

def Stops (file : File) (plan : Plan) (env : Env) : Prop :=
  ∀ fn args choice, file.fnNamed? plan.selector.text = some fn →
    reads plan.arguments env = some args →
    SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text choice →
    ∃ fields, choice = .tag plan.missed.text fields

def samePath (value : Value) (path : Path) : Bool :=
  decide (pathOf value = some path)

def readArgs (file : File) : List String → List Value → List Path → Bool
  | [], [], [] => true
  | ty :: types, .path name parts :: values, expected :: paths =>
    samePath (.path name parts) expected && (choiceOf? file ty name.text).isNone &&
      readArgs file types values paths
  | _, _, _ => false

theorem readArgs_sound {file : File} {env : Env} :
    ∀ {types values paths args}, readArgs file types values paths = true →
      (∀ path ∈ paths, (env.lookup path.root).isSome = true) →
      SourceEvaluatesArgs file true env values types args → reads paths env = some args := by
  intro types values paths
  induction paths generalizing types values with
  | nil =>
    intro args checked _ run
    cases run with
    | nil => rfl
    | @cons _ value _ _ _ _ _ _ _ => cases value <;> contradiction
  | cons path paths ih =>
    intro args checked localNames run
    cases run with
    | nil => contradiction
    | cons first rest =>
      rename_i value values type types headResult tailResults
      unfold readArgs at checked
      split at checked
      · contradiction
      · rename_i ty restTypes name parts restValues expected restPaths typeShape valueShape pathShape
        obtain ⟨rfl, rfl⟩ := List.cons.inj typeShape
        obtain ⟨rfl, rfl⟩ := List.cons.inj valueShape
        obtain ⟨rfl, rfl⟩ := List.cons.inj pathShape
        simp only [Bool.and_eq_true, samePath, decide_eq_true_eq, Option.isNone_iff_eq_none] at checked
        obtain ⟨⟨equal, plain⟩, tail⟩ := checked
        simp [pathOf] at equal
        subst path
        have read : (Path.mk name.text (parts.map Name.text)).read env = some headResult := by
          cases first with
          | tagAlone tag => rw [plain] at tag; contradiction
          | param _ bound projected _ =>
            simp only [Path.read, bound, Option.bind_some]
            exact (projectNames (by simp [Path.names, Function.comp_def])).trans projected
          | value _ missing _ _ _ _ =>
            have held := localNames (Path.mk name.text (parts.map Name.text)) (by simp)
            simp [missing] at held
        have tailRead := ih tail (fun path member => localNames path (List.mem_cons_of_mem _ member)) rest
        simp [reads, read, tailRead]
      · contradiction

def tagSite (file : File) (ty : String) (value : Value) (fieldTag : Name) (tag : Name) : Bool :=
  (site file [fieldTag] ty value).any fun atField =>
    atField.remaining.isEmpty &&
    match atField.value with
    | .path head [] => head.text == tag.text && (choiceOf? file atField.type head.text).isSome
    | _ => false

theorem tagSite_sound {file : File} {env : Env} {ty : String} {value : Value}
    {fieldTag tag : Name} {result : Result}
    (checked : tagSite file ty value fieldTag tag = true)
    (run : SourceEvaluates file true env value ty result) :
    result.project [fieldTag] = some (.tag tag.text []) := by
  obtain ⟨found, named, proof⟩ := (Option.any_eq_true ..).mp checked
  simp only [Bool.and_eq_true, List.isEmpty_iff] at proof
  obtain ⟨part, evaluated, read⟩ := ProjectedValue.site_sound named run
  split at proof <;> try contradiction
  next name shape =>
    rw [shape] at evaluated
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at proof
    obtain ⟨empty, same, choice, declared⟩ := proof
    cases evaluated with
    | tagAlone => simpa [empty, Result.project, same] using read
    | param plain => rw [plain rfl] at declared; contradiction
    | value plain => rw [plain rfl] at declared; contradiction
  next => exact False.elim (by simp at proof)

def preservedRoots (names : List String) : List Step → Bool
  | [] => true
  | .bind name _ _ :: rest => !names.contains name.text && preservedRoots names rest
  | _ => false

def sourcePath (file : File) : List Step → Path → Option Path
  | [], path => some path
  | .bind name type value :: rest, path => do
    let localPath ← sourcePath file rest path
    if localPath.root == name.text then
      copiedPath file type.text value localPath.names
    else some localPath
  | _, _ => none

theorem sourcePath_sound {file : File} {names : List String} {type : String} {value : Value}
    {result : Result} : ∀ {steps env path origin},
    preservedRoots names steps = true → sourcePath file steps path = some origin →
    (env.lookup origin.root).isSome = true →
    SourceEvaluatesBody file true env steps value type result →
    ∃ extended, (∀ n ∈ names, extended.lookup n = env.lookup n) ∧
      (extended.lookup path.root).isSome = true ∧ path.read extended = origin.read env ∧
      SourceEvaluates file true extended value type result := by
  intro steps
  induction steps with
  | nil =>
    intro env path origin _ found bound run
    have same : path = origin := Option.some.inj found
    subst origin
    cases run with
    | ret evaluated => exact ⟨env, by simp, bound, rfl, evaluated⟩
  | cons first rest ih =>
    intro env path origin checked found bound run
    cases run with
    | bind evaluated body =>
      rename_i name ty initial stored
      simp only [preservedRoots, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at checked
      simp only [sourcePath, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨localPath, traced, found⟩ := found
      have keep (n : String) (member : n ∈ names) :
          ((name.text, stored) :: env).lookup n = env.lookup n := by
        have distinct : n ≠ name.text := fun equal => checked.1 (equal ▸ member)
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr distinct]
      have readLocal :
          ((((name.text, stored) :: env).lookup localPath.root).isSome = true) ∧
            localPath.read ((name.text, stored) :: env) = origin.read env := by
        split at found
        · rename_i same
          have copied := ProjectedValue.copiedPath_sound found bound evaluated
          simpa [Path.read, List.lookup_cons, same] using copied
        · rename_i apart
          have equal := Option.some.inj found
          subst origin
          simp [Path.read, List.lookup_cons, apart]
          simpa using bound
      obtain ⟨extended, same, pathBound, read, returned⟩ := ih checked.2 traced readLocal.1 body
      exact ⟨extended, fun n member => (same n member).trans (keep n member),
        pathBound, read.trans readLocal.2, returned⟩

private def sameCopies (file : File) (plan : Plan) (type : String) (value : Value) : Bool :=
  plan.arguments.all fun path =>
    path.root != plan.state.text ||
      decide (copiedPath file type value path.names = some path)

private theorem sameCopies_reads {file : File} {plan : Plan} {type : String}
    {value : Value} {env actual : Env} {old new : Result}
    (bound : env.lookup plan.state.text = some old)
    (transport : ∀ path ∈ plan.arguments, actual.lookup path.root = env.lookup path.root)
    (copied : sameCopies file plan type value = true)
    (run : SourceEvaluates file true actual value type new) :
    reads plan.arguments ((plan.state.text, new) :: env) = reads plan.arguments env := by
  have unchanged (path : Path) (member : path ∈ plan.arguments) :
      path.read ((plan.state.text, new) :: env) = path.read env := by
    by_cases stateRoot : path.root = plan.state.text
    · have copy := List.all_eq_true.mp copied path member
      simp [stateRoot] at copy
      have actualBound : actual.lookup path.root = some old := by rw [transport path member, stateRoot, bound]
      have same := ProjectedValue.copiedPath_sound copy (by simp [actualBound]) run
      have lookup : actual.lookup plan.state.text = some old := by simpa only [stateRoot] using actualBound
      simp [Path.read, stateRoot, lookup, bound] at same ⊢
      exact same
    · simp [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr stateRoot]
  have congruent : ∀ paths, (∀ path ∈ paths, path ∈ plan.arguments) →
      reads paths ((plan.state.text, new) :: env) = reads paths env := by
    intro paths
    induction paths with
    | nil => simp [reads]
    | cons path rest ih =>
      intro sub
      simp only [reads, unchanged path (sub path (by simp)), ih (fun p mem => sub p (List.mem_cons_of_mem _ mem))]
  exact congruent _ (fun _ member => member)

structure Erasure where
  function : Name
  keyRoot : Name
  keyParts : List Name
  queuePath : List Name

private def erasureAt (file : File) (plan : Plan) (type : String) (value : Value) :
    Option Erasure := do
  let found ← site file plan.rank.names type value
  if !found.remaining.isEmpty then none else
  match found.value with
  | .call erase [.path queue queuePath, .path key keyParts] =>
    if samePath (.path queue queuePath) plan.rank then
      some ⟨erase, key, keyParts, queuePath⟩
    else none
  | _ => none

private structure SelectedKey where
  payload : Name
  nested : Option Name

private def SelectedKey.parts (key : SelectedKey) : List Name :=
  key.payload :: key.nested.toList

private def selectedKey (path : Path) (position : Position) : Option SelectedKey :=
  match path.parts with
  | [field] => some ⟨⟨field, position⟩, none⟩
  | [field, key] => some ⟨⟨field, position⟩, some ⟨key, position⟩⟩
  | _ => none

private theorem selectedKey_parts {path : Path} {position : Position} {key : SelectedKey}
    (found : selectedKey path position = some key) : key.parts.map Name.text = path.parts := by
  unfold selectedKey at found
  split at found
  next field shape => cases found; simp [SelectedKey.parts, shape]
  next field key shape => cases found; simp [SelectedKey.parts, shape]
  next => contradiction

private def originChecks (file : File) (picker : FnDecl) (input rowKey : Name) (key : SelectedKey) : Bool :=
  match key.nested with
  | none => ChoiceKeyOrigin.checks file picker ⟨input, rowKey, key.payload⟩
  | some field => field.text == rowKey.text && ChoiceKeyOrigin.checksProjection file picker ⟨input, [], key.payload⟩

private theorem originChecks_sound {file : File} {picker : FnDecl} {env : Env} {rows : List Result}
    {input rowKey : Name} {key : SelectedKey} {choice : Result} {number : Int}
    (checked : originChecks file picker input rowKey key = true)
    (before : env.lookup input.text = some (.list rows))
    (run : SourceEvaluatesBody file true env picker.steps picker.returnValue picker.result.text choice)
    (tagged : ∃ tag fields, choice = .tag tag fields)
    (selected : choice.project key.parts = some (.number number)) :
    ∃ row ∈ rows, row.project [rowKey] = some (.number number) ∧
      ∀ field, key.nested = some field → field.text = rowKey.text ∧ choice.project [key.payload] = some row := by
  cases nested : key.nested with
  | none =>
    have keyFromRow : ChoiceKeyOrigin.checks file picker ⟨input, rowKey, key.payload⟩ = true := by
      simpa [originChecks, nested] using checked
    obtain ⟨row, present, keyRead⟩ :=
      ChoiceKeyOrigin.checks_sound keyFromRow before run (by simpa [SelectedKey.parts, nested] using selected)
    exact ⟨row, present, keyRead, by simp⟩
  | some field =>
    simp only [originChecks, nested, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨tag, fields, rfl⟩ := tagged
    have decomposed : (Result.tag tag fields).project [key.payload, field] =
        ((Result.tag tag fields).project [key.payload]).bind (·.project [field]) := by
      simp only [Result.project]
      cases fields.lookup key.payload.text <;> rfl
    simp only [SelectedKey.parts, nested, Option.toList_some, decomposed] at selected
    cases atPayload : (Result.tag tag fields).project [key.payload] with
    | none => simp [atPayload] at selected
    | some payload =>
      have projected : payload.project [rowKey] = some (.number number) := by
        rw [← projectNames (a := [field]) (by simp [checked.1])]
        simpa [atPayload] using selected
      obtain ⟨row, present, whole⟩ := ChoiceKeyOrigin.checksProjection_sound checked.2 before run atPayload
      simp only [Result.project, Option.some.injEq] at whole
      subst payload
      exact ⟨row, present, projected, fun next equal => by cases equal; exact ⟨checked.1, rfl⟩⟩

private def erasureChecks (file : File) (plan : Plan) (picker erase : FnDecl) (keyRoot : Name)
    (key : SelectedKey) : Bool :=
  match picker.params, erase.params, RankedListDrain.erasedField erase with
  | input :: _, [queue, needle], some field =>
    queue.type.text == input.type.text && (file.listItem? queue.type.text).isSome &&
      queue.name.text != needle.name.text && intBacked file needle.type.text &&
      (choiceOf? file needle.type.text keyRoot.text).isNone &&
      ChoiceKeyOrigin.startsMissing file picker input.name plan.missed &&
      originChecks file picker input.name field key &&
      KeyedErasure.checks file erase ⟨queue.name, needle.name, field⟩
  | _, _, _ => false

private theorem leadingRead {params : List ParamDecl} {param : ParamDecl} {queue : Result}
    {tail : List Result} (first : ∃ rest, params = param :: rest) :
    (bindParams params (queue :: tail)).lookup param.name.text = some queue := by
  obtain ⟨_, rfl⟩ := first
  simp [bindParams]

private theorem eraseBySelector {file : File} {plan : Plan} {picker erase : FnDecl} {env : Env}
    {state selection next : Result} {queueRoot keyRoot : Name} {originKey : SelectedKey}
    {queuePath keyParts : List Name}
    {rows : List Result} {tail : List Result} {type : String} {callee : Name}
    (called : file.fnNamed? callee.text = some erase)
    (checked : erasureChecks file plan picker erase keyRoot originKey = true)
    (queueBound : env.lookup queueRoot.text = some state)
    (readQueue : state.project queuePath = some (.list rows))
    (keyBound : (env.lookup keyRoot.text).isSome = true)
    (sameKey : (Path.mk keyRoot.text (keyParts.map Name.text)).read env = selection.project originKey.parts)
    (chosen : SourceEvaluatesBody file true (bindParams picker.params (.list rows :: tail))
      picker.steps picker.returnValue picker.result.text selection)
    (tagged : ∃ tag fields, selection = .tag tag fields)
    (run : SourceEvaluates file true env (.call callee [.path queueRoot queuePath, .path keyRoot keyParts]) type next) :
    ∃ kept, next = .list kept ∧ kept.length < rows.length ∧
      ∃ (keyField : Name) (key : Int) (row : Result), row ∈ rows ∧
        row.project [keyField] = some (.number key) ∧ kept = TransferFrame.removeKey keyField rows key ∧
        ∀ field, originKey.nested = some field → field.text = keyField.text ∧
          selection.project [originKey.payload] = some row := by
  unfold erasureChecks at checked
  split at checked
  next input inputs queue needle rowField pickerParams eraseParams readField =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at checked
    obtain ⟨_, ⟨element, listType⟩, apart, integer, plain, _, origin, erased⟩ := checked
    cases run with
    | call named actual evaluated =>
      rw [called] at named
      cases named
      rw [eraseParams] at actual
      cases actual with
      | cons queueRun rest =>
        cases rest with
        | cons keyRun rest =>
          cases rest
          have value := read_bound_path (CompatibilityScan.list_no_choice listType _) queueBound queueRun
          rw [readQueue, Option.some.injEq] at value
          obtain ⟨n, keyEq, keyRead⟩ := RelationalGuards.read_bound_number integer plain keyBound keyRun
          rw [sameKey] at keyRead
          obtain ⟨row, present, sameKey, payload⟩ := originChecks_sound origin
            (leadingRead ⟨inputs, pickerParams⟩) chosen tagged keyRead
          subst_vars
          have queueFound : (bindParams erase.params [.list rows, .number n]).lookup queue.name.text =
              some (.list rows) := by simp [eraseParams, bindParams]
          have keyFound : (bindParams erase.params [.list rows, .number n]).lookup needle.name.text =
              some (.number n) := by
            simp [eraseParams, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm apart)]
          obtain ⟨kept, same, less⟩ := KeyedErasure.checks_shortens_int erased queueFound keyFound
            present sameKey evaluated
          have exactEdit := KeyedErasure.checks_sound erased queueFound keyFound evaluated
          exact ⟨kept, same, less, rowField, n, row, present, sameKey, Result.list.inj (same.symm.trans exactEdit), payload⟩
  next => contradiction

private def Good (file : File) (plan : Plan) (env : Env) (state : Result) : Prop :=
  ∃ rows, state.project plan.rank.names = some (.list rows) ∧
    (∀ fields, state.project [plan.phase] = some (.tag plan.finished.text fields) →
      Stops file plan ((plan.state.text, state) :: env))

private def work (plan : Plan) (state : Result) : Nat :=
  match state.project plan.rank.names with
  | some (.list rows) => rows.length
  | _ => 0

structure TransferPlan where
  confirmed : List String
  key : Name
  originalConfirmed : List String

private def TransferPlan.destination (transfer : TransferPlan) (plan : Plan) : Path :=
  ⟨plan.state.text, transfer.confirmed⟩

def observesTransfer (plan : Plan) (transfer : TransferPlan) (state : Result) (lanes : TransferFrame.Lanes) : Prop :=
  state.project (transfer.destination plan).names = some (.list lanes.confirmed) ∧
    state.project plan.rank.names = some (.list lanes.waiting)

private def TransferStep (transfer : Option TransferPlan) (plan : Plan) (old result : Result) : Prop :=
  ∀ pair, transfer = some pair →
    ∀ before, observesTransfer plan pair old before →
      ∃ after edit, observesTransfer plan pair result after ∧ TransferFrame.Step pair.key before after edit

private theorem transferStays {transfer : Option TransferPlan} {plan : Plan} {old result : Result}
    (queue : old.project plan.rank.names = result.project plan.rank.names)
    (confirmed : ∀ pair, transfer = some pair →
      result.project (pair.destination plan).names = old.project (pair.destination plan).names) :
    TransferStep transfer plan old result := by
  intro pair requested before observed
  exact ⟨before, none, ⟨(confirmed pair requested).trans observed.1, queue.symm.trans observed.2⟩, .stay before⟩

private def keepsConfirmed (transfer : Option TransferPlan) (file : File) (plan : Plan)
    (type : String) (result : Value) : Bool :=
  match transfer with
  | none => true
  | some pair => decide (copiedPath file type result (pair.destination plan).names = some (pair.destination plan))

private def confirmedInput (picker : FnDecl) (plan : Plan) (pair : TransferPlan) : Option String :=
  match picker.params, plan.arguments with
  | queue :: confirmed :: _, _ :: second :: _ =>
    if queue.name.text != confirmed.name.text && decide (second = pair.destination plan) then
      some confirmed.name.text
    else none
  | _, _ => none

private theorem confirmedInput_sound {picker : FnDecl} {plan : Plan} {pair : TransferPlan}
    {input : String} {env : Env} {confirmed : List Result} {args : List Result}
    (checked : confirmedInput picker plan pair = some input)
    (before : (pair.destination plan).read env = some (.list confirmed))
    (actual : reads plan.arguments env = some args) :
    (bindParams picker.params args).lookup input = some (.list confirmed) := by
  unfold confirmedInput at checked
  split at checked
  next queue prior params front second paths paramShape argShape =>
    split at checked
    next found =>
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at found
      obtain ⟨apart, same⟩ := found
      cases checked
      rw [argShape, same] at actual
      simp only [reads, before, Option.bind_some] at actual
      obtain ⟨first, _, rest⟩ := Option.bind_eq_some_iff.mp actual
      obtain ⟨middle, remaining, whole⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨tail, _, more⟩ := Option.map_eq_some_iff.mp remaining
      rw [← whole, ← more]
      simp [paramShape, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm apart)]
    next => contradiction
  next => contradiction

private def guardedAppend (file : File) (plan : Plan) (picker : FnDecl) (pair : TransferPlan)
    (selected : Name) (type : String) (branch : MatchArm Value) (key : SelectedKey) : Bool :=
  (confirmedInput picker plan pair).any fun input =>
    (ProjectedAppend.conditionalBody file type branch.result (pair.destination plan).names
      (pair.destination plan) ⟨selected.text, [key.payload.text]⟩ (branch.steps.getD [])).any fun certificate =>
      match picker.params with
      | queue :: _ =>
        ChoiceKeyOrigin.checksEligibleProjection file picker ⟨queue.name, [], key.payload⟩
          (some ⟨input, certificate.val⟩)
      | _ => false

private theorem guardedAppend_sound {file : File} {plan : Plan} {picker : FnDecl} {pair : TransferPlan}
    {selected : Name} {type : String} {branch : MatchArm Value} {key : SelectedKey} {env : Env}
    {waiting confirmed tail : List Result} {choice row result : Result}
    (nsd : NoStoredDefinedOps file)
    (checked : guardedAppend file plan picker pair selected type branch key = true)
    (before : (pair.destination plan).read env = some (.list confirmed))
    (readSelection : reads plan.arguments env = some (.list waiting :: tail))
    (chosen : SourceEvaluatesBody file true (bindParams picker.params (.list waiting :: tail))
      picker.steps picker.returnValue picker.result.text choice)
    (sameRow : choice.project [key.payload] = some row)
    (actualRow : (Path.mk selected.text [key.payload.text]).read env = some row)
    (run : SourceEvaluatesBody file true env (branch.steps.getD []) branch.result type result) :
    result.project (pair.destination plan).names = some (.list (appendItem confirmed row)) := by
  obtain ⟨input, aligned, choiceCheck⟩ := (Option.any_eq_true ..).mp checked
  obtain ⟨certificate, _, checkedSelector⟩ := (Option.any_eq_true ..).mp choiceCheck
  have confirmedBound := confirmedInput_sound aligned before readSelection
  split at checkedSelector
  next queue params hParams =>
    have waitingBound : (bindParams picker.params (.list waiting :: tail)).lookup queue.name.text =
        some (.list waiting) := by simp [hParams, bindParams]
    obtain ⟨carried, _, samePayload, accepted⟩ := ChoiceKeyOrigin.checksEligibleProjection_sound
      checkedSelector waitingBound (by intro _ same; cases Option.some.inj same; simp [confirmedBound]) chosen sameRow
    simp only [Result.project, Option.some.injEq] at samePayload
    subst carried
    obtain ⟨current, bound, permits⟩ := accepted _ rfl
    rw [confirmedBound] at bound
    cases bound
    exact certificate.property env confirmed row result nsd before actualRow permits run
  next => contradiction

private def appendsSelected (transfer : Option TransferPlan) (file : File) (plan : Plan) (picker : FnDecl)
    (selected : Name) (type : String) (branch : MatchArm Value) (key : SelectedKey) : Bool :=
  match transfer with
  | none => true
  | some pair => key.nested.any (fun field => field.text == pair.key.text) &&
      (ProjectedAppend.checks file type branch.result (pair.destination plan).names
        (pair.destination plan) ⟨selected.text, [key.payload.text]⟩ ||
        guardedAppend file plan picker pair selected type branch key)

private def advanced (transfer : Option TransferPlan) (file : File) (plan : Plan) (type : String) (picker : FnDecl)
    (selected : Name) (branch : MatchArm Value) : Bool :=
  preservedRoots [plan.state.text, selected.text] (branch.steps.getD []) &&
  tagSite file type branch.result plan.phase plan.active &&
  (erasureAt file plan type branch.result).any fun use =>
    (sourcePath file (branch.steps.getD []) ⟨use.keyRoot.text, use.keyParts.map Name.text⟩).any fun origin =>
      origin.root == selected.text &&
      (selectedKey origin use.keyRoot.position).any fun key =>
        appendsSelected transfer file plan picker selected type branch key &&
        (file.fnNamed? use.function.text).any fun eraser =>
          erasureChecks file plan picker eraser use.keyRoot key

private def activeArm (transfer : Option TransferPlan) (file : File) (plan : Plan) (type : String) (arm : MatchArm Value) : Bool :=
  match arm.steps.getD [], arm.result with
  | [.bind selected _ (.call select args)], .matchValue subject [] [missing, hit] _ =>
    select.text == plan.selector.text && subject.text == selected.text &&
    selected.text != plan.state.text &&
    !(plan.arguments.any (·.root == selected.text)) &&
    missing.tag.text == plan.missed.text && hit.tag.text != plan.missed.text &&
    (missing.steps.getD []).isEmpty && sameCopies file plan type missing.result &&
    keepsConfirmed transfer file plan type missing.result &&
    tagSite file type missing.result plan.phase plan.finished &&
    (file.fnNamed? select.text).any fun picker =>
      readArgs file (picker.params.map (·.type.text)) args plan.arguments &&
      advanced transfer file plan type picker selected hit
  | _, _ => false

private def checkTurn (transfer : Option TransferPlan) (file : File) (plan : Plan) (type : String) (steps : List Step) (result : Value) : Bool :=
  match steps, result with
  | [.bind phase _ (.path state [phaseField])], .matchValue subject [] [idle, go] _ =>
    state.text == plan.state.text && phaseField.text == plan.phase.text &&
    subject.text == phase.text && phase.text != plan.state.text &&
    !(plan.arguments.any (·.root == phase.text)) &&
    idle.tag.text == plan.finished.text && go.tag.text == plan.active.text &&
    (idle.steps.getD []).isEmpty && samePath idle.result ⟨plan.state.text, []⟩ &&
    (choiceOf? file type plan.state.text).isNone && activeArm transfer file plan type go
  | _, _ => false

private theorem reads_congr {paths : List Path} {env env' : Env}
    (same : ∀ path ∈ paths, env'.lookup path.root = env.lookup path.root) :
    reads paths env' = reads paths env := by
  induction paths with
  | nil => rfl
  | cons path paths ih =>
    simp [reads, Path.read, same path (by simp), ih (fun p m => same p (List.mem_cons_of_mem _ m))]

private theorem putLookup {env : Env} {name root : String} {value : Result}
    (apart : root ≠ name) : (((name, value) :: env).lookup root) = env.lookup root := by
  simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart]

private theorem setSameState {plan : Plan} {env : Env} {state : Result}
    (bound : env.lookup plan.state.text = some state) :
    reads plan.arguments ((plan.state.text, state) :: env) = reads plan.arguments env := by
  apply reads_congr
  intro path _
  by_cases same : path.root = plan.state.text
  · simp [same, bound]
  · exact putLookup same

private theorem readFirst {env : Env} {args : List Result} {rank : Path} {more : List Path}
    {rows : List Result} (found : reads (rank :: more) env = some args)
    (queue : rank.read env = some (.list rows)) :
    ∃ tail, args = .list rows :: tail := by
  simp only [reads, queue, Option.bind_some] at found
  obtain ⟨tail, _, same⟩ := Option.map_eq_some_iff.mp found
  exact ⟨tail, same.symm⟩

private theorem erasureAt_sound {file : File} {plan : Plan} {type : String}
    {value : Value} {erasure : Erasure} {env : Env} {result : Result}
    (found : erasureAt file plan type value = some erasure)
    (run : SourceEvaluates file true env value type result) :
    ∃ queueRoot kept callType, queueRoot.text = plan.rank.root ∧
      erasure.queuePath.map Name.text = plan.rank.parts ∧
      result.project plan.rank.names = some kept ∧
      SourceEvaluates file true env (.call erasure.function
        [.path queueRoot erasure.queuePath, .path erasure.keyRoot erasure.keyParts]) callType kept := by
  unfold erasureAt at found
  obtain ⟨foundSite, locate, typeMatch⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨kept, evaluated, projected⟩ := ProjectedValue.site_sound locate run
  split at typeMatch
  · contradiction
  · rename_i notEmpty
    have empty : foundSite.remaining = [] := by simpa using notEmpty
    split at typeMatch
    next erase queue queuePath key keyParts matchCall =>
      split at typeMatch
      next checks =>
        cases typeMatch
        simp only [samePath, decide_eq_true_eq] at checks
        have pathFields := Option.some.inj checks
        exact ⟨queue, kept, foundSite.type, congrArg Path.root pathFields,
          congrArg Path.parts pathFields,
          by simpa [empty, Result.project] using projected, by simpa [matchCall] using evaluated⟩
      next => contradiction
    next => contradiction

private theorem advance_sound {file : File} {plan : Plan} {type : String} {transfer : Option TransferPlan}
    {picker : FnDecl} {selected : Name} {arm : MatchArm Value} {env : Env}
    {old choice result : Result} {rows tail : List Result}
    (nsd : NoStoredDefinedOps file)
    (checked : advanced transfer file plan type picker selected arm = true)
    (rankRoot : plan.rank.root = plan.state.text)
    (rankBound : env.lookup plan.state.text = some old)
    (queue : old.project plan.rank.names = some (.list rows))
    (choiceBound : env.lookup selected.text = some choice)
    (tagged : ∃ tag fields, choice = .tag tag fields)
    (readSelection : reads plan.arguments env = some (.list rows :: tail))
    (selectionRun : SourceEvaluatesBody file true (bindParams picker.params (.list rows :: tail))
      picker.steps picker.returnValue picker.result.text choice)
    (run : SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type result) :
    ∃ kept, result.project plan.rank.names = some (.list kept) ∧ kept.length < rows.length ∧
      result.project [plan.phase] = some (.tag plan.active.text []) ∧
      (∃ (field : Name) (key : Int), kept = TransferFrame.removeKey field rows key) ∧
      TransferStep transfer plan old result := by
  simp only [advanced, Bool.and_eq_true] at checked
  obtain ⟨⟨preserve, phase⟩, erase⟩ := checked
  obtain ⟨erasure, found, checked⟩ := (Option.any_eq_true ..).mp erase
  obtain ⟨origin, traced, checked⟩ := (Option.any_eq_true ..).mp checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨selectedName, keyCheck⟩ := checked
  obtain ⟨originKey, keyPath, stepsCheck⟩ := (Option.any_eq_true ..).mp keyCheck
  obtain ⟨appends, eraseChecked⟩ := Bool.and_eq_true_iff.mp stepsCheck
  obtain ⟨eraser, named, valid⟩ := (Option.any_eq_true ..).mp eraseChecked
  obtain ⟨extended, sameEnv, keyBound, keyRead, output⟩ :=
    sourcePath_sound preserve traced (by simp [selectedName, choiceBound]) run
  obtain ⟨queueRoot, kept, _, root, fieldsPath, read, invoked⟩ := erasureAt_sound found output
  have queueRead : old.project erasure.queuePath = some (.list rows) := by
    exact (projectNames (by simp [Path.names, Function.comp_def, fieldsPath])).trans queue
  have stateBound : extended.lookup queueRoot.text = some old := by
    rw [root, rankRoot, sameEnv _ (by simp), rankBound]
  have copied : origin.read env = choice.project originKey.parts := by
    simp only [Path.read, selectedName, choiceBound, Option.bind_some]
    apply projectNames
    simpa [Path.names, Function.comp_def] using (selectedKey_parts keyPath).symm
  obtain ⟨updated, rfl, less, field, key, row, member, rowKey, effect, payload⟩ :=
    eraseBySelector named valid stateBound queueRead keyBound (keyRead.trans copied) selectionRun tagged invoked
  refine ⟨updated, read, less, tagSite_sound phase output, ⟨field, key, effect⟩, ?_⟩
  intro pair requested before observed
  have size := Result.list.inj (Option.some.inj (queue.symm.trans observed.2))
  subst rows
  rw [requested] at appends
  simp only [appendsSelected, Bool.and_eq_true] at appends
  obtain ⟨nestedKey, nested, namedKey⟩ := (Option.any_eq_true ..).mp appends.1
  obtain ⟨sameKey, exactRow⟩ := payload nestedKey nested
  have pairedKey : pair.key.text = field.text := (beq_iff_eq.mp namedKey).symm.trans sameKey
  have oldConfirmed : (pair.destination plan).read extended = some (.list before.confirmed) := by
    rw [Path.read]
    have localState := sameEnv plan.state.text (by simp)
    simpa [TransferPlan.destination, localState, rankBound] using observed.1
  have actualPayload : (Path.mk selected.text [originKey.payload.text]).read extended = some row := by
    simp only [Path.read, sameEnv selected.text (by simp), choiceBound, Option.bind_some]
    exact (projectNames (b := [originKey.payload]) (by simp [Path.names])).trans exactRow
  have appended : result.project (pair.destination plan).names = some (.list (appendItem before.confirmed row)) := by
    have alternatives := appends.2
    simp only [Bool.or_eq_true] at alternatives
    rcases alternatives with direct | conditional
    · exact ProjectedAppend.checks_sound direct oldConfirmed actualPayload output
    · have prior : (pair.destination plan).read env = some (.list before.confirmed) := by
        simpa [Path.read, TransferPlan.destination, rankBound] using observed.1
      have picked : (Path.mk selected.text [originKey.payload.text]).read env = some row := by
        simp only [Path.read, choiceBound, Option.bind_some]
        exact (projectNames (b := [originKey.payload]) (by simp [Path.names])).trans exactRow
      exact guardedAppend_sound nsd conditional prior readSelection selectionRun exactRow picked run
  have filtersSame : TransferFrame.removeKey field before.waiting key =
      TransferFrame.removeKey pair.key before.waiting key := by
    unfold TransferFrame.removeKey KeyedErasure.keyMatches
    exact congrArg (List.filter · before.waiting) (funext fun _ => congrArg
      (fun projected => !projected.any (fun rowKey => Op.test .equal rowKey (.number key)))
      (projectNames (by simp [pairedKey])))
  refine ⟨⟨appendItem before.confirmed row, TransferFrame.removeKey pair.key before.waiting key⟩, some ⟨key, row⟩,
    ⟨appended, read.trans (congrArg (some ∘ Result.list) (effect.trans filtersSame))⟩, ?_⟩
  exact .transfer (added := ⟨key, row⟩) member ((projectNames (a := [pair.key]) (b := [field]) (by simp [pairedKey])).trans rowKey)

private theorem callReads {file : File} {env : Env} {fn : FnDecl} {callee : Name} {args : List Value}
    {type : String} {paths : List Path} {result : Result}
    (named : file.fnNamed? callee.text = some fn)
    (checked : readArgs file (fn.params.map (·.type.text)) args paths = true)
    (locals : ∀ path ∈ paths, (env.lookup path.root).isSome = true)
    (run : SourceEvaluates file true env (.call callee args) type result) :
    ∃ values, reads paths env = some values ∧
      SourceEvaluatesBody file true (bindParams fn.params values) fn.steps fn.returnValue fn.result.text result := by
  cases run with
  | call found actual body =>
    rw [named] at found
    cases found
    exact ⟨_, readArgs_sound checked locals actual, body⟩

private theorem rankRead {plan : Plan} {env : Env} {old : Result} {rows : List Result}
    (root : plan.rank.root = plan.state.text)
    (bound : env.lookup plan.state.text = some old)
    (queue : old.project plan.rank.names = some (.list rows)) : plan.rank.read env = some (.list rows) := by
  simp [Path.read, root, bound, queue]

/-- An exact queue update witnessed by one checked turn. -/
def QueueStep (plan : Plan) (old result : Result) : Prop :=
  old.project plan.rank.names = result.project plan.rank.names ∨
    ∃ (rows : List Result) (field : Name) (key : Int),
      old.project plan.rank.names = some (.list rows) ∧
      result.project plan.rank.names = some (.list (rows.filter
        fun row => !KeyedErasure.keyMatches field (.number key) row))

def applyRemovals (rows : List Result) (removals : List (Name × Int)) : List Result :=
  removals.foldl (fun remaining (field, key) =>
    remaining.filter (fun row => !KeyedErasure.keyMatches field (.number key) row)) rows

def QueueFrame (plan : Plan) (original : List Result) (result : Result) : Prop :=
  ∃ removals, result.project plan.rank.names = some (.list (applyRemovals original removals))

theorem QueueFrame.step {plan : Plan} {original : List Result} {old result : Result}
    (frame : QueueFrame plan original old) (transition : QueueStep plan old result) :
    QueueFrame plan original result := by
  obtain ⟨removals, current⟩ := frame
  rcases transition with unchanged | ⟨rows, field, key, read, updated⟩
  · exact ⟨removals, unchanged ▸ current⟩
  · have same := Result.list.inj (Option.some.inj (read.symm.trans current))
    exact ⟨removals ++ [(field, key)], by rw [same] at updated; simpa [applyRemovals, List.foldl_append] using updated⟩

private theorem activeArm_sound {file : File} {plan : Plan} {type : String}
    {transfer : Option TransferPlan} {arm : MatchArm Value} {env actual : Env} {old result : Result} {rows : List Result}
    (nsd : NoStoredDefinedOps file)
    (checked : activeArm transfer file plan type arm = true)
    (rankRoot : plan.rank.root = plan.state.text)
    (first : ∃ rest, plan.arguments = plan.rank :: rest)
    (distinct : plan.active.text ≠ plan.finished.text)
    (queue : old.project plan.rank.names = some (.list rows))
    (transport : ∀ path ∈ plan.arguments, actual.lookup path.root = ((plan.state.text, old) :: env).lookup path.root)
    (locals : ∀ path ∈ plan.arguments, ((((plan.state.text, old) :: env).lookup path.root).isSome = true))
    (run : SourceEvaluatesBody file true actual (arm.steps.getD []) arm.result type result) :
    QueueStep plan old result ∧ TransferStep transfer plan old result ∧ Good file plan env result ∧
      (Stops file plan ((plan.state.text, result) :: env) ∨
        (¬ Stops file plan ((plan.state.text, old) :: env) ∧ work plan result < rows.length)) := by
  have bound : (((plan.state.text, old) :: env).lookup plan.state.text) = some old := by simp
  unfold activeArm at checked
  split at checked
  next selected selectType select args subject missing hit pos steps value =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, List.isEmpty_iff, Bool.not_eq_true'] at checked
    obtain ⟨selectorName, subjectName, apart, fresh, missTag, hitTag, missSteps, keep, keepPair, halt, chosen⟩ := checked
    obtain ⟨picker, found, bothChecked⟩ := (Option.any_eq_true ..).mp chosen
    obtain ⟨checkedArgs, advancing⟩ := Bool.and_eq_true_iff.mp bothChecked
    rw [steps, value] at run
    cases run with
    | bind invoked dispatch =>
      have localActual (path : Path) (member : path ∈ plan.arguments) :
          (actual.lookup path.root).isSome = true := by rw [transport path member]; exact locals path member
      obtain ⟨values, actualReads, chosenRun⟩ := callReads found checkedArgs localActual invoked
      have original : reads plan.arguments ((plan.state.text, old) :: env) = some values :=
        (reads_congr transport).symm.trans actualReads
      obtain ⟨rest, argsShape⟩ := first
      have queueRead := rankRead rankRoot bound queue
      have actualArgs := original
      rw [argsShape] at actualArgs
      obtain ⟨tail, rfl⟩ := readFirst actualArgs queueRead
      have foundSelector : file.fnNamed? plan.selector.text = some picker := selectorName ▸ found
      cases dispatch with
      | ret evaluated =>
        cases evaluated with
        | matchGlobal _ absent _ _ _ _ => simp [subjectName] at absent
        | matchLocal _ known matched branch =>
          simp [subjectName] at known
          subst_vars
          rename_i selectedTag selectedFields selectedArm enabled
          by_cases stopped : (missing.tag.text == selectedTag) = true
          · simp [stopped] at matched
            subst selectedArm
            rw [missSteps] at branch
            cases branch with
            | ret returned =>
              have shadowFree (path : Path) (mem : path ∈ plan.arguments) : path.root ≠ selected.text := by
                intro same
                rw [List.any_eq_true.mpr ⟨path, mem, by simp [same]⟩] at fresh
                contradiction
              have same (path : Path) (mem : path ∈ plan.arguments) :
                  ((selected.text, .tag selectedTag selectedFields) :: actual).lookup path.root =
                  ((plan.state.text, old) :: env).lookup path.root := (putLookup (shadowFree path mem)).trans (transport path mem)
              have copied := sameCopies_reads bound same keep returned
              have exchange : reads plan.arguments ((plan.state.text, result) :: (plan.state.text, old) :: env) =
                  reads plan.arguments ((plan.state.text, result) :: env) := by
                apply reads_congr
                intro path _
                by_cases eq : path.root = plan.state.text
                · simp [eq]
                · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr eq]
              have finished : Stops file plan ((plan.state.text, result) :: env) := by
                intro fn args choice named read interpreted
                rw [← exchange, copied, original, Option.some.injEq] at read
                rw [foundSelector] at named
                cases named
                rw [← read] at interpreted
                have sameResult := body_deterministic nsd interpreted chosenRun
                exact ⟨selectedFields, sameResult.trans (by rw [← beq_iff_eq.mp stopped, missTag])⟩
              have newArgs := exchange.symm.trans (copied.trans original)
              rw [argsShape] at newArgs
              simp only [reads] at newArgs
              obtain ⟨rankValue, rankFound, restFound⟩ := Option.bind_eq_some_iff.mp newArgs
              obtain ⟨values, _, valueEq⟩ := Option.map_eq_some_iff.mp restFound
              have sameRank := (List.cons.inj valueEq).1
              have projected : result.project plan.rank.names = some (.list rows) := by
                simpa [Path.read, rankRoot, sameRank] using rankFound
              have unchanged := queue.trans projected.symm
              refine ⟨Or.inl unchanged, transferStays unchanged ?_, ⟨rows, projected, fun _ _ => finished⟩,
                Or.inl finished⟩
              intro pair requested
              rw [requested] at keepPair
              simp only [keepsConfirmed, decide_eq_true_eq] at keepPair
              have stateLocal : ((selected.text, .tag selectedTag selectedFields) :: actual).lookup
                  (pair.destination plan).root = some old := by
                have mem : plan.rank ∈ plan.arguments := by simp [argsShape]
                have unchanged := same plan.rank mem
                rw [rankRoot] at unchanged
                exact unchanged.trans bound
              have copiedPair := ProjectedValue.copiedPath_sound keepPair (by simp [stateLocal]) returned
              simpa [Path.read, stateLocal] using copiedPair
          · simp only [List.find?_cons, stopped, List.find?_nil] at matched
            split at matched
            next isHit =>
              cases matched
              have stateActual : actual.lookup plan.state.text = some old := by
                have mem : plan.rank ∈ plan.arguments := by simp [argsShape]
                have preserved := transport plan.rank mem
                simpa [rankRoot] using preserved
              have selectorReads : reads plan.arguments ((selected.text, .tag selectedTag selectedFields) :: actual) =
                  some (.list rows :: tail) := by
                rw [← actualReads]
                apply reads_congr
                intro path member
                apply putLookup
                intro same
                rw [List.any_eq_true.mpr ⟨path, member, by simp [same]⟩] at fresh
                contradiction
              obtain ⟨kept, projected, less, phase, ⟨field, key, filter⟩, moved⟩ := advance_sound nsd advancing rankRoot
                (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm apart), stateActual])
                queue (by simp) ⟨selectedTag, selectedFields, rfl⟩ selectorReads chosenRun branch
              refine ⟨Or.inr ⟨rows, field, key, queue, projected.trans (congrArg (some ∘ Result.list) filter)⟩,
                moved, ⟨kept, projected, fun fields claimed => ?_⟩, Or.inr ⟨?_, ?_⟩⟩
              · rw [phase] at claimed
                exact (distinct (Result.tag.inj (Option.some.inj claimed)).1).elim
              · intro done
                obtain ⟨fields, same⟩ := done picker _ _ foundSelector original chosenRun
                exact hitTag ((beq_iff_eq.mp isHit).trans (Result.tag.inj same).1)
              · simpa [work, projected] using less
            next => contradiction
  next => contradiction

private theorem fieldRead {file : File} {type : String} {env : Env} {root field : Name}
    {record result : Result} (bound : env.lookup root.text = some record)
    (run : SourceEvaluates file true env (.path root [field]) type result) :
    record.project [field] = some result := by
  cases run with
  | param _ lookup projected _ => rw [bound] at lookup; cases lookup; exact projected
  | value _ missing _ _ _ _ => rw [bound] at missing; contradiction

private theorem checkTurn_sound {file : File} {plan : Plan} {type : String}
    {transfer : Option TransferPlan} {steps : List Step} {value : Value} {env : Env} {old result : Result}
    (nsd : NoStoredDefinedOps file)
    (checked : checkTurn transfer file plan type steps value = true)
    (rankRoot : plan.rank.root = plan.state.text)
    (first : ∃ rest, plan.arguments = plan.rank :: rest)
    (distinct : plan.active.text ≠ plan.finished.text)
    (locals : ∀ path ∈ plan.arguments, ((((plan.state.text, old) :: env).lookup path.root).isSome = true))
    (good : Good file plan env old)
    (run : SourceEvaluatesBody file true ((plan.state.text, old) :: env) steps value type result) :
    QueueStep plan old result ∧ TransferStep transfer plan old result ∧ Good file plan env result ∧
      (Stops file plan ((plan.state.text, result) :: env) ∨
        (¬ Stops file plan ((plan.state.text, old) :: env) ∧ work plan result < work plan old)) := by
  obtain ⟨rows, queue, valid⟩ := good
  unfold checkTurn at checked
  split at checked
  next phase phaseType state phaseField subject idle go pos =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, List.isEmpty_iff,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at checked
    obtain ⟨stateName, phaseName, subjectName, phaseApart, phaseFresh,
      idleTag, goTag, idleSteps, idleValue, plain, active⟩ := checked
    cases run with
    | bind phaseRun dispatch =>
      have prior := fieldRead (record := old) (by simp [stateName]) phaseRun
      rw [projectNames (b := [plan.phase]) (by simp [phaseName])] at prior
      cases dispatch with
      | ret evaluated =>
        cases evaluated with
        | matchGlobal _ missing _ _ _ _ => simp [subjectName] at missing
        | matchLocal _ known chosen branch =>
          simp [subjectName] at known
          subst_vars
          rename_i phaseTag fields actualArm enabled
          by_cases stops : (idle.tag.text == phaseTag) = true
          · simp [stops] at chosen
            subst actualArm
            simp [samePath] at idleValue
            cases valueEq : idle.result <;> simp [valueEq, pathOf] at idleValue
            case path kept fields =>
              obtain ⟨keptName, empty⟩ := idleValue
              cases empty
              rw [idleSteps, valueEq] at branch
              cases branch with
              | ret evaluated =>
                have actual := read_bound_path (head := kept) (ty := type) (base := old)
                  (by simpa [keptName] using plain)
                  (by simp [List.lookup_cons, keptName, beq_eq_false_iff_ne.mpr (Ne.symm phaseApart)]) evaluated
                simp only [Result.project, Option.some.injEq] at actual
                cases actual
                exact ⟨Or.inl rfl, transferStays rfl (by intros; rfl), ⟨rows, queue, valid⟩, Or.inl (valid fields (by
                  rw [← beq_iff_eq.mp stops, idleTag] at prior
                  exact prior))⟩
          · simp only [List.find?_cons, stops, List.find?_nil] at chosen
            split at chosen
            next isActive =>
              cases chosen
              have transport (path : Path) (member : path ∈ plan.arguments) :
                  (((phase.text, .tag phaseTag fields) :: (plan.state.text, old) :: env).lookup path.root) =
                    (((plan.state.text, old) :: env).lookup path.root) := by
                apply putLookup
                intro same
                rw [List.any_eq_true.mpr ⟨path, member, by simp [same]⟩] at phaseFresh
                contradiction
              have outcome := activeArm_sound nsd active rankRoot first distinct queue transport locals branch
              simpa [work, queue] using outcome
            next => contradiction
  next => contradiction

private def postPaths (plan : Plan) : List Path :=
  plan.arguments.map fun path =>
    if path.root == plan.state.text then ⟨"result", path.parts⟩ else path

private def inferPlan (file : File) (fn : FnDecl) (claim : Claim) : Option Plan := do
  let .compare (.call selector actual) .eq (.path missed []) := claim.holds | none
  let arguments ← actual.mapM pathOf
  let first :: _ := arguments | none
  let .forValue _ _ _ _ _ body _ := fn.returnValue | none
  let .call turn _ := body.result | none
  let callee ← file.fnNamed? turn.text
  let [state, _] := callee.params | none
  let [.bind _ _ (.path _ [phase])] := callee.steps | none
  let .matchValue _ [] [idle, go] _ := callee.returnValue | none
  let rank := Path.mk state.name.text first.parts
  let inputs := arguments.map fun arg => if arg.root == "result" then ⟨state.name.text, arg.parts⟩ else arg
  some ⟨state.name, selector, inputs, rank, phase, go.tag, idle.tag, missed⟩

private def pickerMissing (file : File) (plan : Plan) (rawArgs : List Value) (collectionType : String) : Bool :=
  (file.fnNamed? plan.selector.text).any fun fn =>
    match fn.params with
    | first :: _ => first.type.text == collectionType &&
      ChoiceKeyOrigin.startsMissing file fn first.name plan.missed &&
      readArgs file (fn.params.map (·.type.text)) rawArgs (postPaths plan)
    | _ => false

private def initialTransfer (transfer : Option TransferPlan) (file : File) (plan : Plan)
    (type : String) (input : Name) (seed : Value) : Bool :=
  match transfer with
  | none => true
  | some pair =>
    decide (copiedPath file type seed (pair.destination plan).names =
      some ⟨input.text, pair.originalConfirmed⟩)

private def TransferEvidence (transfer : Option TransferPlan) (plan : Plan) (base : Result)
    (originalWaiting : List Result) (result : Result) : Prop :=
  ∀ pair, transfer = some pair →
    ∀ confirmed,
      base.project (Path.mk "" pair.originalConfirmed).names = some (.list confirmed) →
      ∃ final entries, observesTransfer plan pair result final ∧
        TransferFrame.Frame pair.key ⟨confirmed, originalWaiting⟩ final entries

private def loopChecks (transfer : Option TransferPlan) (file : File) (fn : FnDecl) (plan : Plan) : Bool :=
  match fn.params, fn.steps, fn.returnValue with
  | [input, context], [], .forValue item (.path collection path) collectionType accumulator seed body _ =>
    match body.steps.getD [], body.result with
    | [], .call turn [.path passed [], .path contextPassed []] =>
      collection.text == input.name.text &&
      followParts file input.type.text path == some collectionType &&
      (file.listItem? collectionType).isSome &&
      (choiceOf? file collectionType collection.text).isNone &&
      decide (copiedPath file fn.result.text seed plan.rank.names = some ⟨collection.text, path.map Name.text⟩) &&
      tagSite file fn.result.text seed plan.phase plan.active &&
      item.text != accumulator.text && item.text != context.name.text && accumulator.text != context.name.text &&
      passed.text == accumulator.text && contextPassed.text == context.name.text &&
      plan.phase.text != "" && plan.active.text != plan.finished.text &&
      plan.rank.root == plan.state.text &&
      (match plan.arguments with
        | first :: _ => decide (first = plan.rank)
        | [] => false) &&
      plan.arguments.all (fun arg => arg.root == plan.state.text || arg.root == context.name.text) &&
      plan.state.text != context.name.text && context.name.text != "result" &&
      input.name.text != context.name.text &&
      input.name.text != plan.missed.text && context.name.text != plan.missed.text && plan.missed.text != "result" &&
      (file.fnNamed? turn.text).any (fun turnFn =>
        match turnFn.params with
        | [batchArg, contextArg] =>
          batchArg.name.text == plan.state.text && batchArg.type.text == fn.result.text &&
          contextArg.name.text == context.name.text && contextArg.type.text == context.type.text &&
          turnFn.result.text == fn.result.text &&
          (choiceOf? file batchArg.type.text passed.text).isNone &&
          (choiceOf? file contextArg.type.text contextPassed.text).isNone &&
          checkTurn transfer file plan turnFn.result.text turnFn.steps turnFn.returnValue
        | _ => false) &&
      initialTransfer transfer file plan fn.result.text input.name seed
    | _, _ => false
  | _, _, _ => false

private def checks (transfer : Option TransferPlan) (file : File) (fn : FnDecl) (claim : Claim) (plan : Plan) : Bool :=
  match claim.given, claim.each, claim.holds, fn.returnValue with
  | none, none, .compare (.call selector args) .eq (.path missed []), .forValue _ _ ty _ _ _ _ =>
    selector.text == plan.selector.text && missed.text == plan.missed.text &&
    pickerMissing file plan args ty && loopChecks transfer file fn plan
  | _, _, _, _ => false

def proves (file : File) (fn : FnDecl) (claim : Claim) : Bool :=
  (inferPlan file fn claim).any (checks none file fn claim)

/-- Certify that the ranked drain has an exact paired-transfer trace. -/
def proves_transfer_frame (file : File) (fn : FnDecl) (claim : Claim) (transfer : TransferPlan) : Bool :=
  (inferPlan file fn claim).any (checks (some transfer) file fn claim)

private def initialQueue (fn : FnDecl) : Option Path :=
  match fn.returnValue with
  | .forValue _ collection _ _ _ _ _ => pathOf collection
  | _ => none

/-- The input queue and the corresponding returned projection of a ranked drain. -/
def transferPaths (file : File) (fn : FnDecl) (claim : Claim) : Option (Path × List String) := do
  let queue ← initialQueue fn
  let plan ← inferPlan file fn claim
  some (queue, plan.rank.parts)

def Answers (file : File) (fn : FnDecl) (claim : Claim) (args : List Result) (result : Result) : Prop :=
  proves file fn claim = true →
    (conditionValue file (("result", result) :: bindParams fn.params args) claim.holds).isSome = true

private theorem emptyStops {file : File} {plan : Plan} {env : Env} {type : String}
    {rawArgs : List Value} (checked : pickerMissing file plan rawArgs type = true)
    (first : ∃ rest, plan.arguments = plan.rank :: rest)
    (empty : plan.rank.read env = some (.list [])) : Stops file plan env := by
  intro actual args choice found read ran
  obtain ⟨picker, named, spec⟩ := (Option.any_eq_true ..).mp checked
  cases signature : picker.params with
  | nil => simp [signature] at spec
  | cons param rest =>
    simp only [signature, Bool.and_eq_true, and_assoc] at spec
    obtain ⟨_, starts, _⟩ := spec
    rw [named] at found
    cases found
    obtain ⟨_, shape⟩ := first
    rw [shape] at read
    obtain ⟨tail, rfl⟩ := readFirst read empty
    exact ⟨[], ChoiceKeyOrigin.startsMissing_sound starts (leadingRead ⟨rest, signature⟩) ran⟩

private theorem listShape_of_list {file : File} {type element : String} {r : Result}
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

private theorem twoShapes {file : File} {args : List Result} {first second : ParamDecl}
    (shape : ShapeArgs file args [first, second]) :
    ∃ a b, args = [a, b] ∧ HasShape file a first.type.text ∧ HasShape file b second.type.text := by
  cases shape with
  | cons one rest =>
    cases rest with
    | cons two rest => cases rest; exact ⟨_, _, rfl, one, two⟩

private theorem twoArguments {file : File} {env : Env} {types : List String}
    {first second : Name} {a b : Result} {args : List Result}
    (one : env.lookup first.text = some a) (two : env.lookup second.text = some b)
    (plain : ∃ t u, types = [t, u] ∧ choiceOf? file t first.text = none ∧ choiceOf? file u second.text = none)
    (run : SourceEvaluatesArgs file true env [.path first [], .path second []] types args) :
    args = [a, b] := by
  obtain ⟨_, _, rfl, noOne, noTwo⟩ := plain
  cases run with
  | cons first rest =>
    cases rest with
    | cons second rest =>
      cases rest
      have read₁ := read_bound_path noOne one first
      have read₂ := read_bound_path noTwo two second
      simp only [Result.project, Option.some.injEq] at read₁ read₂
      simp [read₁, read₂]

private theorem bridges {plan : Plan} {input context : ParamDecl} {a b state : Result}
    (roots : plan.arguments.all (fun arg => arg.root == plan.state.text || arg.root == context.name.text) = true)
    (separate : plan.state.text ≠ context.name.text) (contextApart : context.name.text ≠ "result")
    (inputApart : input.name.text ≠ context.name.text) :
    let env := ("result", state) :: bindParams [input, context] [a, b]
    (∀ path ∈ postPaths plan, (env.lookup path.root).isSome = true) ∧
      reads (postPaths plan) env = reads plan.arguments [(plan.state.text, state), (context.name.text, b)] := by
  intro env
  have one : ∀ path ∈ plan.arguments,
      let translated : Path :=
        if path.root == plan.state.text then ⟨"result", path.parts⟩ else path
      (env.lookup translated.root).isSome = true ∧
        translated.read env = path.read [(plan.state.text, state), (context.name.text, b)] := by
    intro path member
    have root := List.all_eq_true.mp roots path member
    simp only [Bool.or_eq_true, beq_iff_eq] at root
    rcases root with root | root
    · simp [root, env, Path.read, Path.names]
    · simp [root, env, Path.read, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm separate),
        beq_eq_false_iff_ne.mpr contextApart, beq_eq_false_iff_ne.mpr (Ne.symm inputApart)]
  constructor
  · intro path member
    obtain ⟨original, mem, rfl⟩ := List.mem_map.mp member
    exact (one original mem).1
  · have go : ∀ list, (∀ path ∈ list, path ∈ plan.arguments) →
        reads (list.map (fun path => if path.root == plan.state.text then ⟨"result", path.parts⟩ else path)) env =
        reads list [(plan.state.text, state), (context.name.text, b)] := by
      intro list
      induction list with
      | nil => simp [reads]
      | cons head tail ih =>
        intro subset
        have read := (one head (subset head (by simp))).2
        rw [List.map_cons, reads, reads, read, ih (fun p m => subset p (List.mem_cons_of_mem _ m))]
    exact go _ (fun _ m => m)

private def LoopInputs (file : File) (fn : FnDecl) (args : List Result) : Prop :=
  ShapeArgs file args fn.params ∨ (args.length = 2 ∧
    ∀ path, initialQueue fn = some path →
      ∃ rows, path.read (bindParams fn.params args) = some (.list rows))

private theorem loopSound {file : File} {fn : FnDecl} {plan : Plan} {rawArgs : List Value}
    {transfer : Option TransferPlan}
    {args : List Result} {result : Result} {collectionType : String}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (inputs : LoopInputs file fn args)
    (checked : loopChecks transfer file fn plan = true)
    (picker : pickerMissing file plan rawArgs collectionType = true)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    (bindParams fn.params args).lookup plan.missed.text = none ∧ plan.missed.text ≠ "result" ∧
    let env := ("result", result) :: bindParams fn.params args
    (∀ path ∈ postPaths plan, (env.lookup path.root).isSome = true) ∧
      Stops file { plan with arguments := postPaths plan } env ∧
      ∃ (inputValue : Name) (base : Result) (collectionPath : List Name) (original : List Result),
        initialQueue fn = some ⟨inputValue.text, collectionPath.map Name.text⟩ ∧
        (bindParams fn.params args).lookup inputValue.text = some base ∧
        base.project collectionPath = some (.list original) ∧
        QueueFrame plan original result ∧ TransferEvidence transfer plan base original result := by
  unfold loopChecks at checked
  split at checked
  next input context item collection path ty accumulator seed body pos signature steps returned =>
    split at checked
    next turn passed contextPassed bodySteps bodyValue =>
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
        Option.isSome_iff_exists, Option.isNone_iff_eq_none] at checked
      obtain ⟨collectionName, collectionTyping, ⟨element, listed⟩, collectionPlain, seedRead, initialPhase,
        _tickState, tickContext, stateContext, passedName, passedContext, _, phases, rankRoot, first,
        roots, distinct, contextApart, inputApart, inputTag, contextTag, resultTag, target, seedTransfer⟩ := checked
      have rankFirst : ∃ tail, plan.arguments = plan.rank :: tail := by
        split at first
        next first more eq =>
          have same := of_decide_eq_true first
          exact ⟨more, by rw [eq, same]⟩
        next => contradiction
      obtain ⟨turnFn, turnNamed, turnOK⟩ := (Option.any_eq_true ..).mp target
      split at turnOK
      next batchArg contextArg turnParams =>
        simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, Option.isNone_iff_eq_none] at turnOK
        obtain ⟨stateName, batchType, contextName, contextType, resultType, plainState, plainContext, turnChecked⟩ := turnOK
        have count : args.length = 2 := by
          rcases inputs with shapes | direct
          · rw [signature] at shapes
            obtain ⟨_, _, rfl, _, _⟩ := twoShapes shapes
            rfl
          · exact direct.1
        obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all
        have collectionBound : (bindParams fn.params [a, b]).lookup collection.text = some a := by
          simp [signature, bindParams, collectionName]
        have initialRead : initialQueue fn = some ⟨collection.text, path.map Name.text⟩ := by
          simp [initialQueue, returned, pathOf]
        obtain ⟨rows, aRead⟩ : ∃ rows, a.project path = some (.list rows) := by
          rcases inputs with shapes | supplied
          · rw [signature] at shapes
            cases shapes with
            | cons aType _ =>
              obtain ⟨listValue, aRead, listShape⟩ := project_shape file listOK path a input.type.text ty aType collectionTyping
              obtain ⟨rows, rfl⟩ := listShape_of_list listed listShape
              exact ⟨rows, aRead⟩
          · obtain ⟨rows, known⟩ := supplied.2 _ initialRead
            simp only [Path.read, collectionBound, Option.bind_some] at known
            exact ⟨rows, (projectNames (by simp [Path.names, Function.comp_def])).symm.trans known⟩
        have missedAbsent : (bindParams fn.params [a, b]).lookup plan.missed.text = none := by
          simp [signature, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm inputTag),
            beq_eq_false_iff_ne.mpr (Ne.symm contextTag)]
        obtain ⟨boundPost, postRead⟩ := bridges (a := a) (b := b) (state := result)
          roots distinct contextApart inputApart
        refine ⟨missedAbsent, resultTag, by simpa [signature] using boundPost, ?_⟩
        have traced : QueueFrame plan rows result ∧ TransferEvidence transfer plan a rows result ∧
            Stops file plan [(plan.state.text, result), (context.name.text, b)] := by
          rw [steps, returned] at run
          cases run with
          | ret value =>
            cases value with
            | forValue _ collect cursor initial folded =>
              have read := read_bound_path collectionPlain collectionBound collect
              rw [aRead, Option.some.injEq] at read
              subst_vars
              simp only [ForCursor.ofResult, Option.some.injEq] at cursor
              subst_vars
              rename_i initialState _enabled
              have copied := ProjectedValue.copiedPath_sound seedRead (by simp [collectionBound]) initial
              simp only [Path.read, collectionBound, Option.bind_some] at copied
              have names : (Path.mk collection.text (path.map Name.text)).names.map Name.text = path.map Name.text := by
                simp [Path.names, Function.comp_def]
              rw [projectNames (b := path) names, aRead] at copied
              have phase := tagSite_sound initialPhase initial
              let ambient : Env := [(context.name.text, b)]
              let invariant := fun state => Good file plan ambient state ∧ QueueFrame plan rows state
              have starting : invariant _ :=
                ⟨⟨rows, copied, fun fields exhausted => by
                    rw [phase] at exhausted
                    exact (phases (Result.tag.inj (Option.some.inj exhausted)).1).elim⟩,
                  ⟨[], copied⟩⟩
              have turnSound : ∀ current state next, invariant state →
                  SourceEvaluatesBody file true ((accumulator.text, state) :: (item.text, current) ::
                    bindParams fn.params [a, b]) (body.steps.getD []) body.result fn.result.text next →
                  invariant next ∧ TransferStep transfer plan state next ∧
                    (Stops file plan ((plan.state.text, next) :: ambient) ∨
                     (¬ Stops file plan ((plan.state.text, state) :: ambient) ∧ work plan next < work plan state)) := by
                · intro current state next valid one
                  rw [bodySteps, bodyValue] at one
                  cases one with
                  | ret invoked =>
                    cases invoked with
                    | call named evaluated execution =>
                      rw [turnNamed] at named
                      cases named
                      have stateValue : (((accumulator.text, state) :: (item.text, current) ::
                          bindParams fn.params [a, b]).lookup passed.text) = some state := by simp [passedName]
                      have contextValue : (((accumulator.text, state) :: (item.text, current) ::
                          bindParams fn.params [a, b]).lookup contextPassed.text) = some b := by
                        simp [passedContext, signature, bindParams, List.lookup_cons,
                          beq_eq_false_iff_ne.mpr (Ne.symm stateContext),
                          beq_eq_false_iff_ne.mpr (Ne.symm tickContext), beq_eq_false_iff_ne.mpr (Ne.symm inputApart)]
                      have actual := twoArguments stateValue contextValue
                        ⟨batchArg.type.text, contextArg.type.text, by simp [turnParams], plainState, plainContext⟩ evaluated
                      rw [actual, turnParams] at execution
                      simp only [bindParams, stateName, contextName] at execution
                      have localBound (p : Path) (member : p ∈ plan.arguments) :
                          ((((plan.state.text, state) :: ambient).lookup p.root).isSome = true) := by
                        have root := List.all_eq_true.mp roots p member
                        simp only [Bool.or_eq_true, beq_iff_eq] at root
                        rcases root with root | root
                        · simp [root]
                        · simp [ambient, root, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
                      obtain ⟨transition, paired, nextGood, stopsOrShrinks⟩ :=
                        checkTurn_sound nsd turnChecked rankRoot rankFirst phases localBound valid.1
                          execution
                      exact ⟨⟨nextGood, valid.2.step transition⟩, paired, stopsOrShrinks⟩
              have frame := folded.keeps (fun held one => (turnSound _ _ _ held one).1) starting
              refine ⟨frame.2, ?_, folded.exhaustsKeeping (work plan) invariant
                (fun state => Stops file plan ((plan.state.text, state) :: ambient)) ?_ (fun valid one => by
                  obtain ⟨next, _, outcome⟩ := turnSound _ _ _ valid one
                  exact ⟨next, outcome⟩) starting (Or.inr ?_)⟩
              · intro pair requested originalConfirmed initialConfirmed
                have onSeed := seedTransfer
                rw [requested] at onSeed
                simp only [initialTransfer, decide_eq_true_eq] at onSeed
                have found := ProjectedValue.copiedPath_sound onSeed (by simp [signature, bindParams]) initial
                have holds : observesTransfer plan pair initialState ⟨originalConfirmed, rows⟩ := by
                  constructor
                  · simp [Path.read, signature, bindParams] at found
                    exact found.trans (by simpa [Path.names] using initialConfirmed)
                  · exact copied
                let held := fun state => invariant state ∧ ∃ lanes entries, observesTransfer plan pair state lanes ∧
                  TransferFrame.Frame pair.key ⟨originalConfirmed, rows⟩ lanes entries
                have initialHeld : held initialState := ⟨starting, _, [], holds, TransferFrame.Frame.initial ..⟩
                have finalFrame := folded.keeps (holds := held) (fun prior one => by
                  obtain ⟨nextValid, paired, _⟩ := turnSound _ _ _ prior.1 one
                  obtain ⟨lanes, entries, seen, traced⟩ := prior.2
                  obtain ⟨nextLanes, edit, seenNext, step⟩ := paired pair requested lanes seen
                  exact ⟨nextValid, nextLanes, entries ++ edit.toList, seenNext, traced.advance step⟩) initialHeld
                exact finalFrame.2
              · intro state valid empty
                obtain ⟨tasks, queue, _⟩ := valid.1
                have zero : tasks = [] := by simpa [work, queue] using empty
                subst tasks
                exact emptyStops picker rankFirst (rankRead rankRoot (by simp) queue)
              · simp [work, copied, ForCursor.remaining]
        refine ⟨?_, ⟨collection, a, path, rows, initialRead, collectionBound, aRead, traced.1, traced.2.1⟩⟩
        intro callee values returned found actual evaluated
        have sameRead : reads (postPaths plan) (("result", result) :: bindParams fn.params [a, b]) =
            reads plan.arguments [(plan.state.text, result), (context.name.text, b)] := by
          simpa [signature] using postRead
        rw [sameRead] at actual
        exact traced.2.2 callee values returned found actual evaluated
      next => contradiction
    next => contradiction
  next => contradiction

/-- The postcondition holds when the selector evaluation has an answer. -/
theorem proves_sound {file : File} {fn : FnDecl} {claim : Claim} {args : List Result} {result : Result}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : proves file fn claim = true) (answered : Answers file fn claim args result)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    claim.each = none ∧ expressionTrue file (("result", result) :: bindParams fn.params args) claim = true := by
  have known := answered checked
  obtain ⟨plan, _, valid⟩ := (Option.any_eq_true ..).mp checked
  unfold checks at valid
  split at valid
  next selector actual missed item collection ty accumulator seed body pos given each holds returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at valid
    obtain ⟨selectorName, missedName, picker, loop⟩ := valid
    obtain ⟨missing, apart, bound, stops, _⟩ := loopSound listOK nsd (.inl shapes) loop picker run
    let env := ("result", result) :: bindParams fn.params args
    have unbound : env.lookup missed.text = none := by
      simp [env, missedName, List.lookup_cons, beq_eq_false_iff_ne.mpr apart, missing]
    change (conditionValue file env claim.holds).isSome = true at known
    rw [holds] at known
    refine ⟨each, ?_⟩
    change expressionTrue file env claim = true
    cases found : evalSourceValue file true claimFuel env (.call selector actual) "" with
    | none => simp [conditionValue, claimValue, found] at known
    | some choice =>
      have evaluated := evalSourceValue_sound file true claimFuel env _ _ _ found
      cases evaluated with
      | call named evalArgs executed =>
        rename_i invoked inputValues
        obtain ⟨callee, selected, details⟩ := (Option.any_eq_true ..).mp picker
        rw [← selectorName, named] at selected
        cases selected
        cases params : invoked.params with
        | nil => simp [params] at details
        | cons first rest =>
          simp only [params, Bool.and_eq_true, and_assoc] at details
          have argSpec : readArgs file (invoked.params.map (·.type.text)) actual (postPaths plan) = true := by
            simpa only [params] using details.2.2
          have read := readArgs_sound argSpec bound evalArgs
          have selected : file.fnNamed? plan.selector.text = some invoked := selectorName ▸ named
          obtain ⟨fields, same⟩ := stops invoked _ choice selected read executed
          have value : claimValue file env (.call selector actual) =
              some (ClaimValue.ofResult (.tag missed.text fields)) := by
            simp [claimValue, found, same, missedName]
          simp [expressionTrue, given, holds, conditionValue, value, claimValue, unbound,
            ClaimValue.ofResult, compareClaim]
  next => contradiction

/-- The same accepted drain has a source-level trace of its exact keyed
removals. Untouched rows survive the trace in their original order. -/
theorem proves_queue_frame {file : File} {fn : FnDecl} {claim : Claim} {args : List Result} {result : Result}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : proves file fn claim = true)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    ∃ (plan : Plan) (inputValue : Name) (base : Result) (path : List Name) (original : List Result),
      inferPlan file fn claim = some plan ∧
      (bindParams fn.params args).lookup inputValue.text = some base ∧
      base.project path = some (.list original) ∧ QueueFrame plan original result := by
  obtain ⟨plan, inferred, valid⟩ := (Option.any_eq_true ..).mp checked
  unfold checks at valid
  split at valid
  next selector actual missed item collection ty accumulator seed body pos given each holds returned =>
    simp only [Bool.and_eq_true, and_assoc] at valid
    obtain ⟨_, _, picker, loop⟩ := valid
    obtain ⟨_, _, _, _, inputValue, base, path, original, _, bound, earlier, framed, _⟩ :=
      loopSound listOK nsd (.inl shapes) loop picker run
    exact ⟨plan, inputValue, base, path, original, inferred, bound, earlier, framed⟩
  next => contradiction

private theorem transferTrace {file : File} {fn : FnDecl} {claim : Claim}
    {args : List Result} {result : Result} {transfer : TransferPlan}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (inputs : LoopInputs file fn args)
    (checked : proves_transfer_frame file fn claim transfer = true)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    ∃ (plan : Plan) (input : Name) (base : Result) (waitingPath : List Name) (waiting : List Result),
      inferPlan file fn claim = some plan ∧
      initialQueue fn = some ⟨input.text, waitingPath.map Name.text⟩ ∧
      (bindParams fn.params args).lookup input.text = some base ∧
      base.project waitingPath = some (.list waiting) ∧
      TransferEvidence (some transfer) plan base waiting result := by
  obtain ⟨plan, inferred, valid⟩ := (Option.any_eq_true ..).mp checked
  unfold checks at valid
  split at valid
  next selector actual missed item collection ty accumulator seed body pos given each holds returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at valid
    obtain ⟨_, _, picker, loop⟩ := valid
    obtain ⟨_, _, _, _, input, base, path, rows, fromInput, bound, earlier, _, paired⟩ :=
      loopSound listOK nsd inputs loop picker run
    exact ⟨plan, input, base, path, rows, inferred, fromInput, bound, earlier, paired⟩
  next => contradiction

/-- An accepted paired drain has a full transfer trace tied to its actual source execution. -/
theorem proves_transfer_frame_sound {file : File} {fn : FnDecl} {claim : Claim}
    {args : List Result} {result : Result} {transfer : TransferPlan}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : proves_transfer_frame file fn claim transfer = true)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    ∃ (plan : Plan) (input : Name) (base : Result) (waitingPath : List Name) (waiting : List Result),
      inferPlan file fn claim = some plan ∧
      (bindParams fn.params args).lookup input.text = some base ∧
      base.project waitingPath = some (.list waiting) ∧
      ∀ confirmed, base.project (Path.mk "" transfer.originalConfirmed).names = some (.list confirmed) →
        ∃ final entries, observesTransfer plan transfer result final ∧
          TransferFrame.Frame transfer.key ⟨confirmed, waiting⟩ final entries := by
  obtain ⟨plan, input, base, path, rows, inferred, _, bound, earlier, paired⟩ :=
    transferTrace listOK nsd (.inl shapes) checked run
  exact ⟨plan, input, base, path, rows, inferred, bound, earlier, paired transfer rfl⟩

/-- Apply a certified paired drain at concrete input and returned paths. -/
theorem proves_transfer_frame_at {file : File} {fn : FnDecl} {claim : Claim}
    {args : List Result} {result : Result} {transfer : TransferPlan} {source : Path} {out : List String}
    {initial : TransferFrame.Lanes}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (arity : args.length = 2)
    (checked : proves_transfer_frame file fn claim transfer = true)
    (paths : transferPaths file fn claim = some (source, out))
    (waiting : source.read (bindParams fn.params args) = some (.list initial.waiting))
    (confirmed : (Path.mk source.root transfer.originalConfirmed).read (bindParams fn.params args) =
      some (.list initial.confirmed))
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    ∃ final entries,
      result.project (Path.mk "" transfer.confirmed).names = some (.list final.confirmed) ∧
      result.project (Path.mk "" out).names = some (.list final.waiting) ∧
      TransferFrame.Frame transfer.key initial final entries := by
  have original : initialQueue fn = some source := by
    unfold transferPaths at paths
    obtain ⟨input, found, rest⟩ := Option.bind_eq_some_iff.mp paths
    obtain ⟨plan, _, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact found
  obtain ⟨plan, input, base, path, rows, inferred, fromInput, bound, earlier, paired⟩ :=
    transferTrace listOK nsd (.inr ⟨arity, fun path expected => by
      rw [original] at expected
      cases expected
      exact ⟨initial.waiting, waiting⟩⟩) checked run
  simp [transferPaths, fromInput, inferred] at paths
  obtain ⟨rfl, rfl⟩ := paths
  have correctRows : rows = initial.waiting := by
    simp only [Path.read, bound, Option.bind_some] at waiting
    have names : (Path.mk input.text (path.map Name.text)).names.map Name.text = path.map Name.text := by
      simp [Path.names, Function.comp_def]
    rw [projectNames names, earlier] at waiting
    simpa using waiting
  subst rows
  simp only [Path.read, bound, Option.bind_some] at confirmed
  have originalConfirmed : base.project (Path.mk "" transfer.originalConfirmed).names =
      some (.list initial.confirmed) := by simpa [Path.names] using confirmed
  obtain ⟨final, entries, observed, frame⟩ := paired transfer rfl initial.confirmed originalConfirmed
  exact ⟨final, entries, observed.1, observed.2, by cases initial; exact frame⟩

end Buttermilk.Verification.RankedRecordDrain
