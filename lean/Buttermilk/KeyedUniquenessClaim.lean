import Buttermilk.KeyedUniqueness
import Buttermilk.ChoiceClaim

/-! Read a count-based uniqueness predicate as a property of the list it
receives. The checks read the actual branches and projections of both scans. -/

namespace Buttermilk.Verification.KeyedUniquenessClaim

open KeyedUniqueness

private def namedTag (file : File) (type tag : String) : Bool :=
  (choiceOf? file type tag).any (·.parts.isEmpty)

private def takesArm (file : File) (type : String) (arms : List (MatchArm Value))
    (source target : String) : Bool :=
  (arms.find? (·.tag.text == source)).any fun arm =>
    (arm.steps.getD []).isEmpty &&
      match arm.result with
      | .path chosen [] => chosen.text == target && namedTag file type target
      | _ => false

private theorem eval_path {file : File} {env : Env} {head : Name} {fields : List Name}
    {type : String} {value result : Result} {fuel : Nat}
    (plain : fields = [] → choiceOf? file type head.text = none)
    (read : env.lookup head.text = some value) (project : value.project fields = some result)
    (admitted : admitsResult file type result = true) :
    evalSourceValue file true (fuel + 1) env (.path head fields) type = some result := by
  cases fields with
  | nil => simp [evalSourceValue, plain rfl, read, project, admitted]
  | cons => simp [evalSourceValue, read, project, admitted]

private theorem eval_tag {file : File} {env : Env} {head : Name} {type : String} {fuel : Nat}
    (tag : namedTag file type head.text = true) :
    evalSourceValue file true (fuel + 1) env (.path head []) type = some (.tag head.text []) := by
  obtain ⟨choice, found, _⟩ := (Option.any_eq_true ..).mp tag
  simp [evalSourceValue, found]

private theorem eval_match_tag {file : File} {env : Env} {subject : Name}
    {arms : List (MatchArm Value)} {pos : Position} {type source target : String} {fields : List (String × Result)}
    {fuel : Nat} (read : env.lookup subject.text = some (.tag source fields))
    (arm : takesArm file type arms source target = true) :
    evalSourceValue file true (fuel + 2) env (.matchValue subject [] arms pos) type =
      some (.tag target []) := by
  obtain ⟨chosen, found, arm⟩ := (Option.any_eq_true ..).mp arm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at arm
  simp only [evalSourceValue, ↓reduceIte, read, found, Option.bind_some, arm.1, evalSourceBody]
  generalize written : chosen.result = value at arm ⊢
  split at arm
  next tag same =>
    simp only [Bool.and_eq_true, beq_iff_eq] at arm
    rw [← arm.2.1]
    exact eval_tag (by simpa [arm.2.1] using arm.2.2)
  next => simp at arm

/-- Run a proved step on a list, with no per-item loss of evaluation depth. -/
private theorem eval_fold_items {σ : Type} (file : File) (env : Env) (body : ConditionalBranch Value)
    (fuel : Nat) (item acc type : String) (encode : σ → Result) (step : σ → Result → σ)
    (rows : List Result)
    (turn : ∀ row ∈ rows, ∀ state,
      evalSourceBody file true fuel ((acc, encode state) :: (item, row) :: env)
        (body.steps.getD []) body.result type = some (encode (step state row)))
    (state : σ) :
    evalSourceFold file true fuel env item acc body type (.items rows) (encode state) =
      some (encode (rows.foldl step state)) := by
  induction rows generalizing state with
  | nil => rw [evalSourceFold]; rfl
  | cons head tail ih =>
    rw [evalSourceFold]
    simp only [ForCursor.advance, turn head (by simp) state, List.foldl_cons]
    exact ih (fun row member => turn row (List.mem_cons_of_mem _ member)) _

/-- The three saturating counts and the field read by their scan. -/
structure CountPlan where
  field : Name
  keyType : String
  listType : String
  zero : String
  one : String
  many : String

private def CountPlan.verdict (p : CountPlan) : Nat → String
  | 0 => p.zero
  | 1 => p.one
  | _ + 2 => p.many

private def CountPlan.countOK (p : CountPlan) (file : File) (type : String)
    (arms : List (MatchArm Value)) : Bool :=
  takesArm file type arms p.zero p.one &&
    takesArm file type arms p.one p.many &&
    takesArm file type arms p.many p.many

private def keyRows (file : File) (p : CountPlan) (rows : List Result) : Prop :=
  ∀ row ∈ rows, ∃ n, row.project [p.field] = some (.number n) ∧
    admitsResult file p.keyType (.number n) = true

private def rowKey (field : Name) (r : Result) : Option Result :=
  r.project [field]

private def countTurn (file : File) (acc item target type : Name)
    (p : CountPlan) (body : ConditionalBranch Value) : Bool :=
  (body.steps.getD []).isEmpty &&
    match body.result with
    | .ifValue op (.path row [field]) (.path key []) operand yes no _ =>
      op.op == .equal && row.text == item.text && field.text == p.field.text &&
        key.text == target.text && operand == p.keyType &&
        (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty &&
        match yes.result, no.result with
        | .matchValue subject [] arms _, .path kept [] =>
          subject.text == acc.text && kept.text == acc.text &&
            (choiceOf? file type.text acc.text).isNone &&
            p.countOK file type.text arms
        | _, _ => false
    | _ => false

private def countPlan (file : File) (field : Name) (keyType listType zero one many : String) :
    Option CountPlan :=
  if intBacked file keyType && zero != one && zero != many && one != many then
    some ⟨field, keyType, listType, zero, one, many⟩
  else none

private def checksCount (file : File) (f : FnDecl) (p : CountPlan) : Bool :=
  match f.params, f.steps, f.returnValue with
  | [rows, target], [], .forValue item (.path list []) listType acc (.path zero []) body _ =>
    list.text == rows.name.text && listType == rows.type.text && listType == p.listType &&
      target.type.text == p.keyType && zero.text == p.zero &&
      (file.listItem? listType).isSome && item.text != acc.text &&
      item.text != target.name.text && acc.text != target.name.text &&
      rows.name.text != target.name.text && namedTag file f.result.text zero.text &&
      (choiceOf? file p.keyType target.name.text).isNone &&
      countTurn file acc item target.name f.result p body
  | _, _, _ => false

private def countCandidate (file : File) (f : FnDecl) : Option CountPlan :=
  match f.params, f.returnValue with
  | [_, target], .forValue _ _ listType _ (.path zero []) body _ => do
    let .ifValue _ (.path _ [field]) _ _ yes _ _ := body.result | none
    let .matchValue _ [] arms _ := yes.result | none
    let starts ← arms.find? (·.tag.text == zero.text)
    let .path one [] := starts.result | none
    let repeats ← arms.find? (·.tag.text == one.text)
    let .path many [] := repeats.result | none
    countPlan file field target.type.text listType zero.text one.text many.text
  | _, _ => none

/-- The recognized counter increments once for a matching row and saturates
at many. Operand paths, tag transitions, and shadowing are all checked. -/
def countFor (file : File) (f : FnDecl) : Option CountPlan :=
  (countCandidate file f).filter (checksCount file f)

private theorem CountPlan.advanceTag {p : CountPlan} {file : File} {type : String}
    {arms : List (MatchArm Value)} (checked : p.countOK file type arms = true) (n : Nat) :
    takesArm file type arms (p.verdict n) (p.verdict (n + 1)) = true := by
  simp only [CountPlan.countOK, Bool.and_eq_true] at checked
  rcases n with _ | _ | n
  · exact checked.1.1
  · exact checked.1.2
  · exact checked.2

private theorem samePart {a b : Name} (same : a.text = b.text) (r : Result) :
    r.project [a] = r.project [b] :=
  projectNames (by simp [same])

private theorem list_admitted {file : File} {type elem : String} (listed : file.listItem? type = some elem)
    (values : List Result) : admitsResult file type (.list values) = true := by
  obtain ⟨decl, name, nonempty, named, body, _⟩ := File.listItem_some listed
  simp [admitsResult, named, body]

private theorem list_no_choice {file : File} {type elem : String} (listed : file.listItem? type = some elem)
    (name : String) : choiceOf? file type name = none := by
  obtain ⟨decl, elemName, nonempty, named, body, _⟩ := File.listItem_some listed
  cases decl
  simp_all [choiceOf?]

private theorem choice_admitted {file : File} {type name : String}
    (choice : (choiceOf? file type name).isSome = true) (tag : String) :
    admitsResult file type (.tag tag []) = true := by
  unfold choiceOf? at choice
  split at choice <;> try contradiction
  rename_i typeDecl choices found shape
  simp_all [admitsResult]

private def countStep (p : CountPlan) (target : Int) (count : Nat) (row : Result) : Nat :=
  count + if rowKey p.field row == some (.number target) then 1 else 0

private theorem eval_countTurn {file : File} {p : CountPlan} {acc item target type : Name}
    {body : ConditionalBranch Value} (checked : countTurn file acc item target type p body = true)
    {env : Env} {row : Result} {n sought : Int} (project : row.project [p.field] = some (.number n))
    (keyAdmitted : admitsResult file p.keyType (.number n) = true)
    (soughtAdmitted : admitsResult file p.keyType (.number sought) = true)
    (targetLookup : env.lookup target.text = some (.number sought))
    (plainTarget : choiceOf? file p.keyType target.text = none)
    (distinct : item.text ≠ acc.text) (distinctTarget : target.text ≠ item.text ∧ target.text ≠ acc.text)
    (choiceType : ∃ tag, (choiceOf? file type.text tag).isSome = true)
    (fuel state : Nat) :
    evalSourceBody file true (fuel + 3)
      ((acc.text, .tag (p.verdict state) []) :: (item.text, row) :: env)
      (body.steps.getD []) body.result type.text =
      some (.tag (p.verdict (countStep p sought state row)) []) := by
  simp only [countTurn, Bool.and_eq_true, List.isEmpty_iff] at checked
  rw [checked.1, evalSourceBody]
  split at checked
  next op rowName field keyName operand yes no pos written =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
    obtain ⟨_, equations, branches⟩ := checked
    obtain ⟨⟨⟨⟨⟨opEq, rowEq⟩, fieldEq⟩, targetEq⟩, typeEq⟩, yesEmpty⟩ := equations.1
    have noEmpty := equations.2
    let inputs : Env := (acc.text, .tag (p.verdict state) []) :: (item.text, row) :: env
    have rowRead : inputs.lookup rowName.text = some row := by
      simp [inputs, List.lookup_cons, rowEq, beq_eq_false_iff_ne.mpr distinct]
    have targetRead : inputs.lookup keyName.text = some (.number sought) := by
      simp [inputs, List.lookup_cons, targetEq, beq_eq_false_iff_ne.mpr distinctTarget.1,
        beq_eq_false_iff_ne.mpr distinctTarget.2, targetLookup]
    have left := eval_path (file := file) (fields := [field]) (fuel := fuel + 1) (type := operand)
      (fun impossible => by cases impossible) rowRead ((samePart fieldEq row).trans project)
      (typeEq ▸ keyAdmitted)
    have right := eval_path (file := file) (fields := []) (fuel := fuel + 1) (type := operand)
      (fun _ => by simpa [targetEq, typeEq] using plainTarget) targetRead rfl (typeEq ▸ soughtAdmitted)
    change evalSourceValue file true (fuel + 3) inputs body.result type.text = _
    rw [written, evalSourceValue]
    change (do
      let a ← evalSourceValue file true (fuel + 2) inputs (.path rowName [field]) operand
      let b ← evalSourceValue file true (fuel + 2) inputs (.path keyName []) operand
      let branch := if op.op.test a b then yes else no
      evalSourceBody file true (fuel + 2) inputs (branch.steps.getD []) branch.result type.text) = _
    have left' : evalSourceValue file true (fuel + 2) inputs (.path rowName [field]) operand = _ := left
    have right' : evalSourceValue file true (fuel + 2) inputs (.path keyName []) operand = _ := right
    simp only [left', right', opEq, Op.test]
    split at branches
    next subject arms matPos kept yesValue noValue =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at branches
      obtain ⟨⟨⟨subjectEq, keptEq⟩, plainKept⟩, countOK⟩ := branches
      by_cases equal : n = sought
      · have subjectRead : inputs.lookup subject.text = some (.tag (p.verdict state) []) := by
          simp [inputs, subjectEq]
        have advances := eval_match_tag (file := file) (pos := matPos) (fuel := fuel)
          subjectRead (p.advanceTag countOK state)
        simp [equal, yesEmpty, yesValue, evalSourceBody, advances, countStep, rowKey, project]
      · have keptRead : inputs.lookup kept.text = some (.tag (p.verdict state) []) := by
          simp [inputs, keptEq]
        have admit : admitsResult file type.text (.tag (p.verdict state) []) = true := by
          obtain ⟨tag, named⟩ := choiceType
          exact choice_admitted named _
        have stay := eval_path (file := file) (fields := []) (fuel := fuel + 1)
          (fun _ => by simpa [keptEq] using plainKept) keptRead rfl admit
        simp [equal, noEmpty, noValue, evalSourceBody, stay, countStep, rowKey, project]
    next => contradiction
  next => simp at checked


private theorem countFold_eq (p : CountPlan) (target : Int) (rows : List Result) (initial : Nat) :
    rows.foldl (countStep p target) initial =
      initial + rows.countP (fun row => rowKey p.field row == some (.number target)) := by
  induction rows generalizing initial with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons, ih, List.countP_cons, countStep]
    omega

private theorem eval_countFor {file : File} {f : FnDecl} {p : CountPlan}
    (checked : countFor file f = some p) (rows : List Result) (target : Int)
    (shaped : keyRows file p rows) (admitted : admitsResult file p.keyType (.number target) = true)
    (fuel : Nat) :
    evalSourceBody file true (fuel + 4) (bindParams f.params [.list rows, .number target])
      f.steps f.returnValue f.result.text =
      some (.tag (p.verdict (rows.countP (fun row => rowKey p.field row == some (.number target)))) []) := by
  obtain ⟨_, check⟩ := Option.filter_eq_some_iff.mp checked
  unfold checksCount at check
  split at check
  next listParam targetParam item listName listType acc zero body pos params steps written =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨root, listTypeEq⟩, sameList⟩, sameTarget⟩, zeroTag⟩, listed⟩, itemAcc⟩,
      itemTarget⟩, accTarget⟩, listTarget⟩, namedZero⟩, targetPlain⟩, turn⟩ := check
    obtain ⟨elem, listItem⟩ := Option.isSome_iff_exists.mp listed
    let inputs : Env := [(listParam.name.text, .list rows), (targetParam.name.text, .number target)]
    have listRead : inputs.lookup listName.text = some (.list rows) := by simp [inputs, root]
    have targetRead : inputs.lookup targetParam.name.text = some (.number target) := by
      simp [inputs, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm listTarget)]
    have collection := eval_path (file := file) (fields := []) (fuel := fuel + 2)
      (fun _ => list_no_choice listItem listName.text) listRead rfl (list_admitted listItem rows)
    have start := eval_tag (env := inputs) (head := zero) (fuel := fuel + 2) namedZero
    have folded := eval_fold_items file inputs body (fuel + 3) item.text acc.text f.result.text
      (fun n => .tag (p.verdict n) []) (countStep p target) rows
      (fun row member state => by
        obtain ⟨value, project, keyAdmitted⟩ := shaped row member
        exact eval_countTurn turn project keyAdmitted admitted targetRead targetPlain itemAcc
          ⟨Ne.symm itemTarget, Ne.symm accTarget⟩
          ⟨zero.text, by
            obtain ⟨v, found, _⟩ := (Option.any_eq_true ..).mp namedZero
            simp [found]⟩ fuel state) 0
    rw [countFold_eq, Nat.zero_add] at folded
    rw [params, steps, written, evalSourceBody]
    change evalSourceValue file true (fuel + 4) inputs _ _ = _
    rw [evalSourceValue]
    change (do
      let values ← evalSourceValue file true (fuel + 3) inputs (.path listName []) listType
      let cursor ← ForCursor.ofResult values
      let start ← evalSourceValue file true (fuel + 3) inputs (.path zero []) f.result.text
      evalSourceFold file true (fuel + 3) inputs item.text acc.text body f.result.text cursor start) = _
    have collection' : evalSourceValue file true (fuel + 3) inputs (.path listName []) listType = _ := collection
    have start' : evalSourceValue file true (fuel + 3) inputs (.path zero []) f.result.text = _ := start
    simpa [collection', start', ForCursor.ofResult, CountPlan.verdict, zeroTag] using folded
  next => contradiction


private theorem count_signature {file : File} {f : FnDecl} {p : CountPlan}
    (checked : countFor file f = some p) :
    f.params.map (·.type.text) = [p.listType, p.keyType] := by
  obtain ⟨_, check⟩ := Option.filter_eq_some_iff.mp checked
  unfold checksCount at check
  split at check
  next listParam targetParam item listName listType acc zero body pos params steps written =>
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, listTypeEq⟩, sameList⟩, sameTarget⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := check
    simp [params, ← listTypeEq, sameList, sameTarget]
  next => contradiction

/-- The outer scan checks the keys in one input list using a checked counter. -/
structure UniquePlan where
  classifier : FnDecl
  counter : CountPlan
  safe : String
  repeated : String

private def UniquePlan.verdict (p : UniquePlan) (safe : Bool) : String :=
  if safe then p.safe else p.repeated

private def keepsArm (arms : List (MatchArm Value)) (tag acc : String) : Bool :=
  (arms.find? (·.tag.text == tag)).any fun arm =>
    (arm.steps.getD []).isEmpty &&
      match arm.result with
      | .path kept [] => kept.text == acc
      | _ => false

private def uniqueTurn (file : File) (input item acc type : Name)
    (p : UniquePlan) (body : ConditionalBranch Value) : Bool :=
  match body.steps.getD [], body.result with
  | [.bind counter t (.call fn [.path rows [], .path row [field]])], .matchValue seen [] arms _ =>
    fn.text == p.classifier.name.text && t.text == p.classifier.result.text &&
      rows.text == input.text && row.text == item.text && field.text == p.counter.field.text &&
      seen.text == counter.text && counter.text != acc.text &&
      (choiceOf? file type.text acc.text).isNone &&
      keepsArm arms p.counter.zero acc.text && keepsArm arms p.counter.one acc.text &&
      takesArm file type.text arms p.counter.many p.repeated
  | _, _ => false

private def checksUnique (file : File) (f : FnDecl) (p : UniquePlan) : Bool :=
  match f.params, f.steps, f.returnValue with
  | [input], [], .forValue item (.path root []) listType acc (.path initial []) body _ =>
    root.text == input.name.text && listType == input.type.text && listType == p.counter.listType &&
      initial.text == p.safe && p.safe != p.repeated && namedTag file f.result.text p.safe &&
      item.text != acc.text && item.text != input.name.text && acc.text != input.name.text &&
      uniqueTurn file input.name item acc f.result p body
  | _, _, _ => false

private def uniqueCandidate (file : File) (f : FnDecl) : Option UniquePlan :=
  match f.returnValue with
  | .forValue _ _ _ _ (.path initial []) body _ => do
    let [.bind _ _ (.call callee _)] := body.steps.getD [] | none
    let .matchValue _ [] arms _ := body.result | none
    let classifier ← file.fnNamed? callee.text
    let plan ← countFor file classifier
    let arm ← arms.find? (·.tag.text == plan.many)
    let .path repeated [] := arm.result | none
    if callee.text == classifier.name.text then
      some ⟨classifier, plan, initial.text, repeated.text⟩
    else none
  | _ => none

/-- Read a uniqueness predicate whose outer fold remembers any repeated key. -/
def uniqueFor (file : File) (f : FnDecl) : Option UniquePlan :=
  (uniqueCandidate file f).filter (checksUnique file f)

private theorem keep_match_tag {file : File} {env : Env} {subject : Name}
    {arms : List (MatchArm Value)} {pos : Position} {type tag acc : String}
    {fields : List (String × Result)} {fuel : Nat} {state : Result}
    (read : env.lookup subject.text = some (.tag tag fields)) (keep : env.lookup acc = some state)
    (plain : choiceOf? file type acc = none) (admitted : admitsResult file type state = true)
    (arm : keepsArm arms tag acc = true) :
    evalSourceValue file true (fuel + 2) env (.matchValue subject [] arms pos) type = some state := by
  obtain ⟨chosen, found, arm⟩ := (Option.any_eq_true ..).mp arm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at arm
  simp only [evalSourceValue, ↓reduceIte, read, found, Option.bind_some, arm.1, evalSourceBody]
  generalize written : chosen.result = value at arm ⊢
  cases value with
  | path name parts =>
    cases parts with
    | nil =>
      have nameEq : name.text = acc := beq_iff_eq.mp arm.2
      exact eval_path (fields := []) (fun _ => nameEq.symm ▸ plain) (nameEq.symm ▸ keep) rfl admitted
    | cons => simp at arm
  | _ => simp at arm

private theorem uniqueCandidate_classifier {file : File} {f : FnDecl} {p : UniquePlan}
    (parsed : uniqueCandidate file f = some p) :
    file.fnNamed? p.classifier.name.text = some p.classifier ∧ countFor file p.classifier = some p.counter := by
  unfold uniqueCandidate at parsed
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨classifier, named, plan, proof, arm, found, repeated⟩ := parsed
  split at repeated <;> try contradiction
  split at repeated <;> try contradiction
  rename_i same
  cases repeated
  exact ⟨(beq_iff_eq.mp same) ▸ named, proof⟩

private def countOf (p : CountPlan) (rows : List Result) (row : Result) : Nat :=
  rows.countP (fun other => rowKey p.field other == rowKey p.field row)

private def safeStep (p : UniquePlan) (rows : List Result) (safe : Bool) (row : Result) : Bool :=
  safe && decide (countOf p.counter rows row ≤ 1)

private theorem eval_uniqueTurn {file : File} {input item acc type : Name} {p : UniquePlan}
    {body : ConditionalBranch Value} (checked : uniqueTurn file input item acc type p body = true)
    (named : file.fnNamed? p.classifier.name.text = some p.classifier)
    (counter : countFor file p.classifier = some p.counter)
    {env : Env} {rows : List Result} {row : Result} (listRead : env.lookup input.text = some (.list rows))
    (listed : ∃ elem, file.listItem? p.counter.listType = some elem)
    (keys : keyRows file p.counter rows) (member : row ∈ rows)
    (different : item.text ≠ acc.text ∧ item.text ≠ input.text ∧ acc.text ≠ input.text)
    (safeTag : namedTag file type.text p.safe = true) (fuel : Nat) (safe : Bool) :
    evalSourceBody file true (fuel + 6)
      ((acc.text, .tag (p.verdict safe) []) :: (item.text, row) :: env)
      (body.steps.getD []) body.result type.text =
      some (.tag (p.verdict (safeStep p rows safe row)) []) := by
  unfold uniqueTurn at checked
  split at checked
  next countName t classifier listName rowName field subject arms pos bound written =>
    rw [bound, written, evalSourceBody]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨callEq, typeEq⟩, inputEq⟩, rowEq⟩, fieldEq⟩, seenEq⟩, counterAcc⟩, plain⟩, zero⟩,
      one⟩, many⟩ := checked
    obtain ⟨elem, listType⟩ := listed
    obtain ⟨n, projected, admitted⟩ := keys row member
    let inputs : Env := (acc.text, .tag (p.verdict safe) []) :: (item.text, row) :: env
    have collection : inputs.lookup listName.text = some (.list rows) := by
      simp [inputs, List.lookup_cons, inputEq, beq_eq_false_iff_ne.mpr (Ne.symm different.2.1),
        beq_eq_false_iff_ne.mpr (Ne.symm different.2.2), listRead]
    have selected : inputs.lookup rowName.text = some row := by
      simp [inputs, List.lookup_cons, rowEq, beq_eq_false_iff_ne.mpr different.1]
    have givenList : evalSourceValue file true (fuel + 5) inputs (.path listName []) p.counter.listType = _ :=
      eval_path (fields := []) (fun _ => list_no_choice listType _) collection rfl (list_admitted listType rows)
    have givenKey : evalSourceValue file true (fuel + 5) inputs (.path rowName [field]) p.counter.keyType = _ :=
      eval_path (fun impossible => by cases impossible) selected ((samePart fieldEq row).trans projected) admitted
    have callFound : file.fnNamed? classifier.text = some p.classifier := by simpa [callEq] using named
    have argsRun : evalSourceArgs file true (fuel + 5) inputs [.path listName [], .path rowName [field]]
        (p.classifier.params.map (·.type.text)) = some [.list rows, .number n] := by
      rw [count_signature counter]
      simp [evalSourceArgs, givenList, givenKey]
    have countRun := eval_countFor counter rows n keys admitted (fuel + 1)
    have counted : evalSourceValue file true (fuel + 6) inputs
        (.call classifier [.path listName [], .path rowName [field]]) t.text =
          some (.tag (p.counter.verdict (countOf p.counter rows row)) []) := by
      rw [evalSourceValue, callFound]
      change (match evalSourceArgs file true (fuel + 5) inputs
          [.path listName [], .path rowName [field]] (p.classifier.params.map (·.type.text)) with
        | some rs => evalSourceBody file true (fuel + 5) (bindParams p.classifier.params rs)
            p.classifier.steps p.classifier.returnValue p.classifier.result.text
        | none => none) = _
      rw [argsRun]
      simpa [countOf, rowKey, projected] using countRun
    change (match evalSourceValue file true (fuel + 6) inputs
        (.call classifier [.path listName [], .path rowName [field]]) t.text with
      | some v => evalSourceBody file true (fuel + 6) ((countName.text, v) :: inputs) []
          (.matchValue subject [] arms pos) type.text
      | none => none) = _
    rw [counted]
    simp only [evalSourceBody]
    let state := Result.tag (p.verdict safe) []
    let boundInputs : Env := (countName.text, .tag (p.counter.verdict (countOf p.counter rows row)) []) :: inputs
    change evalSourceValue file true (fuel + 6) boundInputs (.matchValue subject [] arms pos) type.text = _
    have countRead : boundInputs.lookup subject.text =
        some (.tag (p.counter.verdict (countOf p.counter rows row)) []) := by simp [boundInputs, seenEq]
    have oldRead : boundInputs.lookup acc.text = some state := by
      simp [boundInputs, inputs, state, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm counterAcc)]
    have oldAdmit : admitsResult file type.text state = true := by
      obtain ⟨choice, found, _⟩ := (Option.any_eq_true ..).mp safeTag
      exact choice_admitted (name := p.safe) (by simp [found]) _
    cases total : countOf p.counter rows row with
    | zero =>
      have read : boundInputs.lookup subject.text = some (.tag p.counter.zero []) := by
        simpa [total, CountPlan.verdict] using countRead
      have step := keep_match_tag (pos := pos) (fuel := fuel + 4) read oldRead plain oldAdmit zero
      simpa [safeStep, total, state] using step
    | succ total' =>
      cases total' with
      | zero =>
        have read : boundInputs.lookup subject.text = some (.tag p.counter.one []) := by
          simpa [total, CountPlan.verdict] using countRead
        have step := keep_match_tag (pos := pos) (fuel := fuel + 4) read oldRead plain oldAdmit one
        simpa [safeStep, total, state] using step
      | succ more =>
        have read : boundInputs.lookup subject.text = some (.tag p.counter.many []) := by
          simpa [total, CountPlan.verdict] using countRead
        have step := eval_match_tag (pos := pos) (fuel := fuel + 4) read many
        simpa [safeStep, total, UniquePlan.verdict] using step
  next => contradiction


private theorem safeFold_eq (p : UniquePlan) (rows scan : List Result) (safe : Bool) :
    scan.foldl (safeStep p rows) safe = (safe && scan.all fun row => decide (countOf p.counter rows row ≤ 1)) := by
  induction scan generalizing safe with
  | nil => simp
  | cons head tail ih => simp [List.foldl_cons, ih, safeStep, Bool.and_assoc]

private theorem scan_unique (p : UniquePlan) (rows : List Result) :
    (rows.all fun row => decide (countOf p.counter rows row ≤ 1)) =
      decide (Unique (rowKey p.counter.field) rows) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, unique_iff_count]
  have same (a b : Option Result) : (a == b) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [countOf, same]

private theorem unique_signature {file : File} {f : FnDecl} {p : UniquePlan}
    (checked : uniqueFor file f = some p) :
    f.params.map (·.type.text) = [p.counter.listType] := by
  obtain ⟨_, check⟩ := Option.filter_eq_some_iff.mp checked
  unfold checksUnique at check
  split at check
  next input item root listType acc initial body pos params steps written =>
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, listTypeEq⟩, sameList⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := check
    simp [params, ← listTypeEq, sameList]
  next => contradiction

private theorem eval_uniqueFor {file : File} {f : FnDecl} {p : UniquePlan}
    (checked : uniqueFor file f = some p) (rows : List Result)
    (listed : ∃ elem, file.listItem? p.counter.listType = some elem)
    (keys : keyRows file p.counter rows) (fuel : Nat) :
    evalSourceBody file true (fuel + 7) (bindParams f.params [.list rows]) f.steps f.returnValue f.result.text =
      some (.tag (p.verdict (decide (Unique (rowKey p.counter.field) rows))) []) := by
  obtain ⟨candidate, check⟩ := Option.filter_eq_some_iff.mp checked
  obtain ⟨named, counter⟩ := uniqueCandidate_classifier candidate
  unfold checksUnique at check
  split at check
  next input item root listType acc initial body pos params steps written =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rootEq, listTypeEq⟩, sameList⟩, safeEq⟩, _⟩, safeTag⟩, itemAcc⟩, itemInput⟩,
      accInput⟩, turn⟩ := check
    obtain ⟨elem, listItem⟩ := listed
    have listItemHere : file.listItem? listType = some elem := by simpa [sameList] using listItem
    let inputs : Env := [(input.name.text, .list rows)]
    have inputRead : inputs.lookup input.name.text = some (.list rows) := by simp [inputs]
    have rootRead : inputs.lookup root.text = some (.list rows) := by simp [inputs, rootEq]
    have collection : evalSourceValue file true (fuel + 6) inputs (.path root []) listType = _ :=
      eval_path (fields := []) (fun _ => list_no_choice listItemHere root.text)
        rootRead rfl (list_admitted listItemHere rows)
    have start : evalSourceValue file true (fuel + 6) inputs (.path initial []) f.result.text = _ :=
      eval_tag (head := initial) (by simpa [safeEq] using safeTag)
    have folded := eval_fold_items file inputs body (fuel + 6) item.text acc.text f.result.text
      (fun safe => .tag (p.verdict safe) []) (safeStep p rows) rows
      (fun row member safe => eval_uniqueTurn turn named counter inputRead ⟨elem, listItem⟩
        keys member ⟨itemAcc, itemInput, accInput⟩ safeTag fuel safe) true
    rw [safeFold_eq, Bool.true_and, scan_unique] at folded
    rw [params, steps, written, evalSourceBody]
    change evalSourceValue file true (fuel + 7) inputs _ _ = _
    rw [evalSourceValue]
    change (do
      let values ← evalSourceValue file true (fuel + 6) inputs (.path root []) listType
      let cursor ← ForCursor.ofResult values
      let initial ← evalSourceValue file true (fuel + 6) inputs (.path initial []) f.result.text
      evalSourceFold file true (fuel + 6) inputs item.text acc.text body f.result.text cursor initial) = _
    simpa [collection, start, ForCursor.ofResult, UniquePlan.verdict, safeEq] using folded
  next => contradiction


private def fieldValue (field : Name) : Value → Option Value
  | .parts fields _ => (fields.find? fun entry => entry.1.text == field.text).map Prod.snd
  | _ => none

private theorem fieldEval {file : File} {env : Env} {field : Name} {value : Value} :
    ∀ {written types parts}, SourceEvaluatesFields file true env written types parts →
      (written.find? fun entry => entry.1.text == field.text).map Prod.snd = some value →
      ∃ type result, parts.lookup field.text = some result ∧ SourceEvaluates file true env value type result
  | _, _, _, .nil, found => by simp at found
  | _, _, _, @SourceEvaluatesFields.cons _ _ _ head v members t ts first rest ev tail, found => by
    by_cases nameEq : head.text = field.text
    · simp [nameEq] at found
      subst value
      exact ⟨t, first, by simp [List.lookup_cons, nameEq], ev⟩
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr nameEq, Bool.false_eq_true, ↓reduceIte] at found
      obtain ⟨type, result, projected, evaluated⟩ := fieldEval (field := field) tail found
      exact ⟨type, result, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm nameEq), projected], evaluated⟩

private theorem rowField_sound {file : File} {env : Env} {field : Name} {value rowExpr : Value}
    {type : String} {row : Result}
    (written : fieldValue field rowExpr = some value)
    (run : SourceEvaluates file true env rowExpr type row) :
    ∃ atType result, rowKey field row = some result ∧ SourceEvaluates file true env value atType result := by
  cases rowExpr with
  | parts fields pos =>
    cases run with
    | parts evaluated =>
      obtain ⟨ty, result, read, ev⟩ := fieldEval evaluated written
      exact ⟨ty, result, by simp [rowKey, Result.project, read], ev⟩
  | _ => simp [fieldValue] at written

private theorem numberPath {file : File} {env : Env} {name : Name} {parts : List Name}
    {type : String} {value : Result} {n : Int}
    (lookup : env.lookup name.text = some value)
    (run : SourceEvaluates file true env (.path name parts) type (.number n)) :
    value.project parts = some (.number n) := by
  cases run with
  | param _ bound field _ =>
    rw [lookup] at bound
    cases bound
    exact field
  | value _ absent _ _ _ _ => simp [lookup] at absent

private def isAppend (arm : MatchArm Value) : Bool :=
  match arm.result with
  | .listAppend .. => true
  | _ => false

/-- The input path used as the key of the new row and the decision tag on
which the row is appended. -/
private structure AppendPlan where
  selected : Name
  key : Name
  parts : List Name
  decision : Value
  decisionType : Name
  binding : Name

private def AppendPlan.goal (p : AppendPlan) (input field : Name) (elem : String) : ChoiceClaim.EachGoal :=
  ⟨field, input, [], elem,
    ⟨.isnt p.selected.text,
      .atom ⟨.item [field.text], EachCondition.signsOf .eq, .input p.key.text (p.parts.map Name.text)⟩⟩⟩

private def appendFor (file : File) (claims : Relations.ClaimCheck) (f : FnDecl)
    (input field : Name) (elem : String) : Option AppendPlan :=
  match f.steps, f.returnValue with
  | [.bind binding decisionType decision], .matchValue _ [] arms _ => do
    let arm ← arms.find? isAppend
    let row ← appendedRow f.returnValue arm.tag.text
    let .path key parts ← fieldValue field row | none
    let p := ⟨arm.tag, key, parts, decision, decisionType, binding⟩
    if key.text != binding.text && f.params.any (·.name.text == key.text) &&
        selectsAppend file f input.text arm.tag.text &&
        ChoiceClaim.provesEachCall file claims f (p.goal input field elem) p.decision
    then some p else none
  | _, _ => none

private theorem appendFor_details {file : File} {claims : Relations.ClaimCheck} {f : FnDecl}
    {input field : Name} {elem : String} {p : AppendPlan}
    (checked : appendFor file claims f input field elem = some p) :
    f.steps = [.bind p.binding p.decisionType p.decision] ∧ p.key.text ≠ p.binding.text ∧
      (f.params.any (·.name.text == p.key.text)) = true ∧
      selectsAppend file f input.text p.selected.text = true ∧
      ChoiceClaim.provesEachCall file claims f (p.goal input field elem) p.decision = true ∧
      ∃ row, appendedRow f.returnValue p.selected.text = some row ∧
        fieldValue field row = some (.path p.key p.parts) := by
  unfold appendFor at checked
  split at checked
  next binding decisionType decision _ arms _ steps ret =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨arm, _, row, appended, value, keyValue, rest⟩ := checked
    split at rest <;> try contradiction
    rename_i root parts path
    split at rest <;> try contradiction
    rename_i yes
    cases rest
    simp only [Bool.and_eq_true, bne_iff_ne] at yes
    exact ⟨steps, yes.1.1.1, yes.1.1.2, yes.1.2, yes.2, row, appended, keyValue⟩
  next => contradiction

private theorem appendFor_preserves {file : File} {claims : Relations.ClaimCheck} {f : FnDecl}
    {input field : Name} {elem : String} {p : AppendPlan} {args rows : List Result} {r : Result}
    (checked : appendFor file claims f input field elem = some p)
    (nsd : NoStoredDefinedOps file)
    (eachCallee : ChoiceClaim.CalleeEachChoices file claims)
    (shapes : ShapeArgs file args f.params)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (read : (bindParams f.params args).lookup input.text = some (.list rows))
    (numeric : ∀ row ∈ rows, ∃ n, rowKey field row = some (.number n))
    (valid : Unique (rowKey field) rows)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ result, r = .list result ∧ Unique (rowKey field) result := by
  obtain ⟨steps, freshName, isParam, selected, proof, appended, written, keyValue⟩ := appendFor_details checked
  refine selectsAppend_preserves selected read valid ?_ run
  intro decision decisionType name fields rowValue rowType row bind rowWritten rowRun conflict decisionRun
  rw [steps] at bind
  simp only [List.cons.injEq, StepOf.bind.injEq, and_true] at bind
  obtain ⟨rfl, rfl, rfl⟩ := bind
  rw [written] at rowWritten
  cases rowWritten
  obtain ⟨old, member, equal⟩ := conflict
  obtain ⟨n, projected⟩ := numeric old member
  obtain ⟨atType, value, key, fromPath⟩ := rowField_sound keyValue rowRun
  rw [projected, key] at equal
  cases equal
  obtain ⟨param, found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr (List.any_eq_true.mp isParam))
  obtain ⟨owner, bound, _⟩ := shapedParameter shapes found
  have original : (((p.binding.text, Result.tag p.selected.text fields) :: bindParams f.params args) : Env).lookup
      p.key.text = some owner := by
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr freshName, bound]
  have comesFrom := numberPath original fromPath
  let q := p.goal input field elem
  have owes : q.goal.given.value file (bindParams f.params args) old = true := by
    have left : old.project (EachCondition.named [field.text]) = some (.number n) :=
      (projectNames (by simp [EachCondition.named])).trans projected
    have right : owner.project (EachCondition.named (p.parts.map Name.text)) = some (.number n) :=
      (projectNames (by simp [EachCondition.named, Function.comp_def])).trans comesFrom
    simp [q, AppendPlan.goal, EachCondition.Cond.value, EachCondition.Atom.value,
      EachCondition.Operand.key, EachCondition.Operand.result, EachCondition.keyOf,
      EachCondition.signsOf, EachCondition.Signs.test, left, right, bound]
  have verdict := ChoiceClaim.provesEachCall_sound nsd eachCallee
    shapes models (by simp [q, AppendPlan.goal, read, Result.project]) member owes proof decisionRun
  simp [q, AppendPlan.goal, ChoiceClaim.Test.eval, ChoiceClaim.chosen] at verdict


private structure Goal where
  input : Name
  predicate : FnDecl
  unique : UniquePlan
  elem : String

private def goalFor (file : File) (f : FnDecl) (c : Claim) : Option Goal :=
  match c.each, c.given, c.holds with
  | none, some (.compare (.call before [.path input []]) .eq (.path valid [])),
    .compare (.call after [.path result []]) .eq (.path validAfter []) => do
    let predicate ← file.fnNamed? before.text
    let unique ← uniqueFor file predicate
    let param ← f.params.find? (·.name.text == input.text)
    let elem ← file.listItem? unique.counter.listType
    if before.text == after.text && validAfter.text == valid.text && valid.text == unique.safe &&
        !f.params.any (·.name.text == valid.text) && valid.text != "result" && result.text == "result" &&
        input.text != "result" && param.type.text == unique.counter.listType &&
        f.result.text == unique.counter.listType &&
        followParts file elem [unique.counter.field] == some unique.counter.keyType &&
        intBacked file unique.counter.keyType then
      some ⟨input, predicate, unique, elem⟩
    else none
  | _, _, _ => none

/-- Preserve a checked keyed predicate through a sublist or one fresh append. -/
def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    (filterInput file f).any (·.text == goal.input.text) ||
      (appendFor file claims f goal.input goal.unique.counter.field goal.elem).isSome

private theorem listShape {file : File} {type elem : String} {r : Result}
    (listed : file.listItem? type = some elem) (shape : HasShape file r type) :
    ∃ rows, r = .list rows ∧ ShapeItems file rows elem := by
  obtain ⟨decl, item, nonEmpty, named, body, same⟩ := File.listItem_some listed
  cases shape with
  | list named' body' _ _ items =>
    rw [named] at named'
    cases named'
    rw [body] at body'
    cases body'
    exact ⟨_, rfl, same ▸ items⟩
  | range found _ _ _ => cases decl; simp_all [File.rangeItem?]
  | number named' body' _ | decimal named' body' _ | text named' body' _ | parts named' body' _ | tag named' body' _ _ =>
    rw [named] at named'
    cases named'
    simp [body] at body'

private theorem typedKeys {file : File} {p : CountPlan} {rows : List Result} {elem : String}
    (listOK : ListOK file) (numeric : intBacked file p.keyType = true)
    (field : followParts file elem [p.field] = some p.keyType) (shapes : ShapeItems file rows elem) :
    keyRows file p rows := by
  intro row member
  obtain ⟨keyValue, projected, shape⟩ := project_shape file listOK [p.field] row elem p.keyType
    (EveryItem.shapeItem shapes row member) field
  obtain ⟨n, rfl⟩ := integerShape numeric shape
  exact ⟨n, projected, shape_admits shape⟩

private theorem uniqueCall {file : File} {predicate : FnDecl} {p : UniquePlan} {fn input : Name}
    {env : Env} {rows : List Result} {elem : String}
    (named : file.fnNamed? fn.text = some predicate)
    (checked : uniqueFor file predicate = some p)
    (listed : file.listItem? p.counter.listType = some elem)
    (keys : keyRows file p.counter rows) (read : env.lookup input.text = some (.list rows)) :
    claimValue file env (.call fn [.path input []]) =
      some (.other (.tag (p.verdict (decide (Unique (rowKey p.counter.field) rows))) [])) := by
  have inputValue : evalSourceValue file true 9999 env (.path input []) p.counter.listType = _ :=
    eval_path (fields := []) (fun _ => list_no_choice listed _) read rfl (list_admitted listed rows)
  have body := eval_uniqueFor checked rows ⟨elem, listed⟩ keys 9992
  rw [claimValue]
  change (evalSourceValue file true (9999 + 1) env (.call fn [.path input []]) "").map ClaimValue.ofResult = _
  rw [evalSourceValue, named]
  simp [unique_signature checked, evalSourceArgs, inputValue, body, ClaimValue.ofResult]

private theorem unique_tags {file : File} {f : FnDecl} {p : UniquePlan}
    (checked : uniqueFor file f = some p) : p.safe ≠ p.repeated := by
  obtain ⟨_, check⟩ := Option.filter_eq_some_iff.mp checked
  unfold checksUnique at check
  split at check
  next =>
    simp only [Bool.and_eq_true, bne_iff_ne] at check
    exact check.1.1.1.1.1.2
  next => contradiction

/-- Read the pure predicate on shaped inputs and apply the preservation proof
to its actual key. An append uses the verified decision guarantee through
the same callee proof interface as other quantified choices. -/
theorem proves_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim}
    {args : List Result} {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (eachCallee : ChoiceClaim.CalleeEachChoices file claims)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (checked : proves file claims f c = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    c.each = none ∧ expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  obtain ⟨goal, parsed, preserved⟩ := (Option.any_eq_true ..).mp checked
  unfold goalFor at parsed
  split at parsed
  next before input valid after result validAfter each given holds =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨predicate, named, unique, recognized, param, found, elem, listed, accepted⟩ := parsed
    split at accepted <;> try contradiction
    rename_i conditions
    cases accepted
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at conditions
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sameFn, sameTag⟩, tagName⟩, tagAbsent⟩, notTag⟩, resultName⟩,
      notInput⟩, inputType⟩, resultType⟩, field⟩, numeric⟩ := conditions
    obtain ⟨inputValue, bound, inputShape⟩ := shapedParameter shapes found
    obtain ⟨rows, rfl, rowShapes⟩ := listShape listed (inputType ▸ inputShape)
    obtain ⟨out, rfl, outShapes⟩ := listShape listed (resultType ▸ shape)
    have keys := typedKeys listOK numeric field rowShapes
    have outKeys := typedKeys listOK numeric field outShapes
    let env : Env := ("result", .list out) :: bindParams f.params args
    have inputRead : env.lookup input.text = some (.list rows) := by
      simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr notInput, bound]
    have resultRead : env.lookup result.text = some (.list out) := by simp [env, resultName]
    have tagRead : env.lookup valid.text = none := by
      simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr notTag, absentInput _ _ _ tagAbsent]
    have tagSafe : env.lookup unique.safe = none := by simpa [tagName] using tagRead
    have prior := uniqueCall named recognized listed keys inputRead
    have subsequent := uniqueCall (sameFn ▸ named) recognized listed outKeys resultRead
    refine ⟨each, ?_⟩
    by_cases safe : Unique (rowKey unique.counter.field) rows
    · have kept : Unique (rowKey unique.counter.field) out := by
        simp only [Bool.or_eq_true] at preserved
        rcases preserved with filtered | appended
        · obtain ⟨filterRoot, filter, sameRoot⟩ := (Option.any_eq_true ..).mp filtered
          have matching : filterRoot.text = input.text := beq_iff_eq.mp sameRoot
          obtain ⟨r, value, uniqueResult⟩ := filterInput_preserves filter (matching.symm ▸ bound) safe run
          cases value
          exact uniqueResult
        · obtain ⟨append, yes⟩ := Option.isSome_iff_exists.mp appended
          obtain ⟨r, value, uniqueResult⟩ := appendFor_preserves yes nsd eachCallee shapes models
            bound (fun row inRows => by obtain ⟨n, projected, _⟩ := keys row inRows; exact ⟨n, projected⟩) safe run
          cases value
          exact uniqueResult
      change expressionTrue file env c = true
      simp [expressionTrue, given, holds, conditionValue, prior, subsequent, claimValue, compareClaim,
        tagSafe, safe, kept, UniquePlan.verdict, tagName, sameTag]
    · have distinct := unique_tags recognized
      change expressionTrue file env c = true
      simp [expressionTrue, given, holds, conditionValue, prior, subsequent, claimValue, compareClaim,
        tagSafe, safe, UniquePlan.verdict, tagName, sameTag, distinct, Ne.symm distinct]
  next => contradiction

end Buttermilk.Verification.KeyedUniquenessClaim
