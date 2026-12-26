import Buttermilk.Eval

/-! A list with distinct keys keeps that property when it gains a fresh key or
loses occurrences. A sublist accounts for multiplicity as well as membership. -/

namespace Buttermilk.KeyedUniqueness

variable {α κ : Type} {key : α → κ}

/-- Different positions have different keys, including when entire rows are equal. -/
def Unique (key : α → κ) (rows : List α) : Prop :=
  rows.Pairwise fun a b => key a ≠ key b

instance [DecidableEq κ] (rows : List α) : Decidable (Unique key rows) :=
  inferInstanceAs (Decidable (rows.Pairwise fun a b => key a ≠ key b))

theorem of_sublist {rows kept : List α} (unique : Unique key rows)
    (sublist : List.Sublist kept rows) : Unique key kept :=
  unique.sublist sublist

theorem append_fresh {rows : List α} {row : α} (unique : Unique key rows)
    (fresh : ∀ old ∈ rows, key old ≠ key row) : Unique key (rows ++ [row]) := by
  change List.Pairwise _ (rows ++ [row])
  rw [List.pairwise_append]
  exact ⟨unique, by simp, by simpa using fresh⟩

/-- A whole-list scan can check counts for keys drawn from the list itself.
Checking only those keys still detects identical rows at different positions. -/
theorem unique_iff_count [DecidableEq κ] {rows : List α} :
    Unique key rows ↔ ∀ row ∈ rows, rows.countP (fun old => decide (key old = key row)) ≤ 1 := by
  induction rows with
  | nil => simp [Unique]
  | cons head tail ih =>
    rw [Unique, List.pairwise_cons, ← Unique, ih]
    constructor
    · rintro ⟨fresh, smaller⟩ row member
      by_cases same : key head = key row
      · have absent : tail.countP (fun old => decide (key old = key row)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro old inTail equal
          exact fresh old inTail (same.trans (of_decide_eq_true equal).symm)
        simp [same, absent]
      · have inTail : row ∈ tail := (List.mem_cons.mp member).resolve_left (fun sameRow =>
          same (congrArg key sameRow).symm)
        simpa [List.countP_cons, same] using smaller row inTail
    · intro all
      refine ⟨?_, ?_⟩
      · intro row member equal
        have headCount := all head (by simp)
        have positive : 0 < tail.countP (fun old => decide (key old = key head)) :=
          List.countP_pos_iff.mpr ⟨row, member, decide_eq_true equal.symm⟩
        rw [List.countP_cons_of_pos (by simp)] at headCount
        omega
      · intro row member
        have bound := all row (List.mem_cons_of_mem _ member)
        rw [List.countP_cons] at bound
        omega

/-- A filter turn may retain its accumulator or append the current row once.
A decision can select either outcome, and bindings must preserve both names. -/
private def filterTurn (file : File) (item acc : String) (listType elemType : String) :
    Nat → List Step → Value → Bool
  | 0, _, _ => false
  | fuel + 1, .bind name _ _ :: rest, value =>
    name.text != item && name.text != acc && filterTurn file item acc listType elemType fuel rest value
  | _ + 1, _ :: _, _ => false
  | fuel + 1, [], value =>
    match value with
    | .path name [] =>
      name.text == acc && (choiceOf? file listType name.text).isNone
    | .listAppend (.path target []) (.path row []) _ receiver =>
      receiver == listType && target.text == acc && row.text == item &&
        (choiceOf? file listType target.text).isNone && (choiceOf? file elemType row.text).isNone
    | .ifValue _ _ _ _ yes no _ =>
      filterTurn file item acc listType elemType fuel (yes.steps.getD []) yes.result &&
        filterTurn file item acc listType elemType fuel (no.steps.getD []) no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm => filterTurn file item acc listType elemType fuel (arm.steps.getD []) arm.result
    | _ => false

theorem boundPath {file : File} {env : List (String × Result)} {name : Name} {type : String} {value r : Result}
    (plain : choiceOf? file type name.text = none) (atName : env.lookup name.text = some value)
    (ev : SourceEvaluates file true env (.path name []) type r) : r = value := by
  cases ev with
  | tagAlone named => simp [plain] at named
  | param _ read project _ =>
    have same := Option.some.inj (read.symm.trans atName)
    subst same
    simpa [Result.project] using project.symm
  | value _ absent _ _ _ _ => simp [atName] at absent

private theorem filterTurn_sound {file : File} {item acc : String} {listType elemType : String}
    (listItem : file.listItem? listType = some elemType) {fuel : Nat} {steps : List Step}
    {value : Value} {env : List (String × Result)} {row : Result} {kept : List Result} {r : Result}
    (rowBound : env.lookup item = some row) (accBound : env.lookup acc = some (.list kept))
    (checked : filterTurn file item acc listType elemType fuel steps value = true)
    (run : SourceEvaluatesBody file true env steps value listType r) :
    r = .list kept ∨ r = .list (appendItem kept row) := by
  induction fuel generalizing steps value env r with
  | zero => simp [filterTurn] at checked
  | succ fuel ih =>
    cases run with
    | bind bind more =>
      simp only [filterTurn, Bool.and_eq_true, bne_iff_ne] at checked
      apply ih _ _ checked.2 more
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm checked.1.1), rowBound]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm checked.1.2), accBound]
    | ret ev =>
      simp only [filterTurn] at checked
      split at checked
      next name =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
        exact Or.inl (boundPath checked.2 (checked.1 ▸ accBound) ev)
      next targetName rowName _ receiver =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
        obtain ⟨⟨⟨⟨sameType, sameTarget⟩, sameRow⟩, targetPlain⟩, rowPlain⟩ := checked
        subst receiver
        cases ev with
        | listAppend found targetEv rowEv =>
          rw [listItem] at found
          cases found
          have before := boundPath targetPlain (sameTarget ▸ accBound) targetEv
          have added := boundPath rowPlain (sameRow ▸ rowBound) rowEv
          simp [Result.list.inj before, added]
      next _ _ _ _ yes no _ =>
        simp only [Bool.and_eq_true] at checked
        cases ev with
        | ifValue _ _ _ branch =>
          split at branch
          · exact ih rowBound accBound checked.1 branch
          · exact ih rowBound accBound checked.2 branch
      next _ arms _ =>
        simp only [List.all_eq_true] at checked
        cases ev with
        | matchLocal _ _ arm branch =>
          exact ih rowBound accBound (checked _ (List.mem_of_find?_eq_some arm)) branch
        | matchGlobal _ _ _ _ arm branch =>
          exact ih rowBound accBound (checked _ (List.mem_of_find?_eq_some arm)) branch
      next => contradiction

/-- Recognize the input to a fold that produces a sublist. -/
def filterInput (file : File) (f : FnDecl) : Option Name :=
  match f.steps, f.returnValue with
  | [], .forValue item (.path root []) collectionType acc (.list [] _) body _ => do
    let element ← file.listItem? collectionType
    if collectionType == f.result.text && item.text != acc.text &&
        (choiceOf? file collectionType root.text).isNone &&
        filterTurn file item.text acc.text collectionType element 64 (body.steps.getD []) body.result
    then some root
    else none
  | _, _ => none

private theorem filterFold_sound {file : File} {item acc : Name} {listType elemType : String}
    {env : List (String × Result)} {body : ConditionalBranch Value} {remaining kept : List Result} {r : Result}
    (listItem : file.listItem? listType = some elemType) (different : item.text ≠ acc.text)
    (checked : filterTurn file item.text acc.text listType elemType 64 (body.steps.getD []) body.result = true)
    (run : SourceEvaluatesFor file true env item.text acc.text body listType (.items remaining) (.list kept) r) :
    ∃ result, r = .list result ∧ List.Sublist result (kept ++ remaining) := by
  induction remaining generalizing kept r with
  | nil =>
    cases run with
    | done => exact ⟨kept, rfl, by simp⟩
    | next advance => simp [ForCursor.advance] at advance
  | cons first rest ih =>
    cases run with
    | done advance => simp [ForCursor.advance] at advance
    | next advance turn tail =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
      obtain ⟨rfl, rfl⟩ := advance
      have rowBound : (((acc.text, Result.list kept) :: (item.text, first) :: env) : List (String × Result)).lookup
          item.text = some first := by
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different]
      have accBound : (((acc.text, Result.list kept) :: (item.text, first) :: env) : List (String × Result)).lookup
          acc.text = some (.list kept) := by simp
      rcases filterTurn_sound listItem rowBound accBound checked turn with retained | appended
      · rw [retained] at tail
        obtain ⟨result, eq, sub⟩ := ih tail
        exact ⟨result, eq, sub.trans ((List.Sublist.refl kept).append ((List.Sublist.refl rest).cons first))⟩
      · rw [appended] at tail
        obtain ⟨result, eq, sub⟩ := ih tail
        exact ⟨result, eq, by simpa [appendItem, List.append_assoc] using sub⟩

/-- Every execution of a recognized filter returns a sublist of the input. -/
theorem filterInput_sound {file : File} {f : FnDecl} {input : Name} {env : List (String × Result)} {rows : List Result}
    {r : Result} (checked : filterInput file f = some input) (read : env.lookup input.text = some (.list rows))
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    ∃ result, r = .list result ∧ List.Sublist result rows := by
  unfold filterInput at checked
  split at checked
  next item root listType acc listPos body foldPos steps ret =>
    cases found : file.listItem? listType with
    | none => simp [found] at checked
    | some elemType =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at checked
      split at checked <;> try contradiction
      rename_i recognized
      cases checked
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at recognized
      obtain ⟨⟨⟨sameType, different⟩, plain⟩, turn⟩ := recognized
      rw [← sameType, steps, ret] at run
      cases run with
      | ret ev =>
        cases ev with
        | forValue _ list cursor initial folded =>
          have readRows := boundPath plain read list
          cases readRows
          simp [ForCursor.ofResult] at cursor
          subst cursor
          cases initial with
          | list items =>
            cases items
            simpa using filterFold_sound found different turn folded
  next => contradiction


/-- A recognized filter preserves uniqueness for any key. -/
theorem filterInput_preserves {file : File} {f : FnDecl} {input : Name}
    {env : List (String × Result)} {rows : List Result} {r : Result} {key : Result → κ}
    (checked : filterInput file f = some input) (read : env.lookup input.text = some (.list rows))
    (valid : Unique key rows) (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    ∃ result, r = .list result ∧ Unique key result := by
  obtain ⟨result, returned, kept⟩ := filterInput_sound checked read run
  exact ⟨result, returned, of_sublist valid kept⟩

/-- Any existing matching row rules out selection. Selection thus allows a
single append without adding a repeated key. -/
theorem append_after_selection {rows : List α} {row : α} {selected : Prop}
    (valid : Unique key rows) (accepted : selected)
    (rejected : ∀ old ∈ rows, key old = key row → ¬ selected) :
    Unique key (rows ++ [row]) :=
  append_fresh valid fun old member equal => rejected old member equal accepted

/-- In an append update, one selected tag permits an append to the original
list. The other arms return that list unchanged. -/
private def appendArm (input selected listType : String) (arm : MatchArm Value) : Bool :=
  (arm.steps.getD []).isEmpty &&
    if arm.tag.text == selected then
      match arm.result with
      | .listAppend (.path root []) _ _ receiver => root.text == input && receiver == listType
      | _ => false
    else
      match arm.result with
      | .path root [] => root.text == input
      | _ => false

/-- The value appended by the selected arm, if that arm appends. -/
def appendedRow (value : Value) (selected : String) : Option Value :=
  match value with
  | .matchValue _ [] arms _ => do
    let arm ← arms.find? (·.tag.text == selected)
    let .listAppend _ row _ _ := arm.result | none
    some row
  | _ => none

/-- The recognized match appends at most once, and only on the selected tag. -/
def selectsAppend (file : File) (f : FnDecl) (input selected : String) : Bool :=
  match f.steps, f.returnValue with
  | [.bind decision _ _], .matchValue subject [] arms _ =>
    decision.text == subject.text && decision.text != input &&
      (choiceOf? file f.result.text input).isNone &&
      arms.all (appendArm input selected f.result.text)
  | _, _ => false

private theorem appendArm_unchanged {file : File} {input selected type : String}
    {arm : MatchArm Value} {env : List (String × Result)} {rows : List Result} {r : Result}
    (plain : choiceOf? file type input = none) (read : env.lookup input = some (.list rows))
    (different : arm.tag.text ≠ selected) (checked : appendArm input selected type arm = true)
    (run : SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type r) :
    r = .list rows := by
  simp only [appendArm, Bool.and_eq_true, List.isEmpty_iff, beq_eq_false_iff_ne.mpr different,
    Bool.false_eq_true, ↓reduceIte] at checked
  rw [checked.1] at run
  cases run with
  | ret ev =>
    split at checked
    next name written =>
      rw [written] at ev
      have same : name.text = input := beq_iff_eq.mp checked.2
      exact boundPath (same.symm ▸ plain) (same.symm ▸ read) ev
    next => simp at checked

private theorem appendArm_appends {file : File} {input selected type : String}
    {arm : MatchArm Value} {env : List (String × Result)} {rows : List Result} {r : Result}
    (plain : choiceOf? file type input = none)
    (read : env.lookup input = some (.list rows))
    (sameTag : arm.tag.text = selected) (checked : appendArm input selected type arm = true)
    (run : SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type r) :
    ∃ itemType rowValue row,
      (∃ root name, arm.result = .listAppend (.path root []) rowValue name type) ∧
        file.listItem? type = some itemType ∧ SourceEvaluates file true env rowValue itemType row ∧
        r = .list (appendItem rows row) := by
  simp only [appendArm, Bool.and_eq_true, List.isEmpty_iff, sameTag, beq_self_eq_true, ↓reduceIte] at checked
  rw [checked.1] at run
  cases run with
  | ret ev =>
    split at checked
    next root value name receiver written =>
      rw [written] at ev
      obtain ⟨sameRoot, sameReceiver⟩ := Bool.and_eq_true_iff.mp checked.2
      have same : root.text = input := beq_iff_eq.mp sameRoot
      have sameType : receiver = type := beq_iff_eq.mp sameReceiver
      subst receiver
      cases ev with
      | listAppend typed before row =>
        have retained := boundPath (same.symm ▸ plain) (same.symm ▸ read) before
        exact ⟨_, value, _, ⟨root, name, written⟩, typed, row, congrArg (fun items => Result.list (appendItem items _))
          (Result.list.inj retained)⟩
    next => simp at checked

/-- A recognized pickup changes the input only by appending one row. The
evaluation of the decision and the new row are exposed to check freshness
against the callee's selected-tag guarantee. -/
private theorem selectsAppend_cases {file : File} {f : FnDecl} {input selected : String}
    {env : List (String × Result)} {rows : List Result} {r : Result}
    (checked : selectsAppend file f input selected = true)
    (read : env.lookup input = some (.list rows))
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    (r = .list rows ∧
      ∃ decision decisionType name tag fields,
        f.steps = [.bind name decisionType decision] ∧
        SourceEvaluates file true env decision decisionType.text (.tag tag fields) ∧
        tag ≠ selected) ∨
      ∃ decision decisionType name fields rowValue rowType row,
        f.steps = [.bind name decisionType decision] ∧
        SourceEvaluates file true env decision decisionType.text (.tag selected fields) ∧
        appendedRow f.returnValue selected = some rowValue ∧
        file.listItem? f.result.text = some rowType ∧
        SourceEvaluates file true ((name.text, .tag selected fields) :: env) rowValue rowType row ∧
        r = .list (appendItem rows row) := by
  unfold selectsAppend at checked
  split at checked
  next name decisionType decision subject arms _ steps ret =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none, List.all_eq_true] at checked
    obtain ⟨⟨⟨sameName, distinct⟩, noTag⟩, armChecked⟩ := checked
    rw [steps, ret] at run
    cases run with
    | bind decide branch =>
      rename_i value
      have inputRead : (((name.text, value) :: env).lookup input) = some (.list rows) := by
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm distinct), read]
      cases branch with
      | ret ev =>
        cases ev with
        | matchGlobal _ absent _ _ _ _ =>
          simp [← sameName] at absent
        | matchLocal enabled found arm branch =>
          rename_i tag fields matchedArm
          simp only [List.lookup_cons, ← sameName, beq_self_eq_true, Option.some.injEq] at found
          subst found
          have accepted := armChecked _ (List.mem_of_find?_eq_some arm)
          have actual := List.find?_some arm
          simp only [beq_iff_eq] at actual
          by_cases selectedArm : matchedArm.tag.text = selected
          · obtain ⟨rowType, rowValue, row, ⟨root, method, wrote⟩, listed, rowRun, append⟩ :=
              appendArm_appends (selected := selected) noTag inputRead selectedArm accepted branch
            have eqTag : tag = selected := actual.symm.trans selectedArm
            rw [eqTag] at decide rowRun
            have pulled : appendedRow f.returnValue selected = some rowValue := by
              rw [eqTag] at arm
              simp [appendedRow, ret, arm, wrote]
            exact Or.inr ⟨decision, decisionType, name, _, rowValue, rowType, row, steps, decide, pulled, listed, rowRun, append⟩
          · exact Or.inl ⟨appendArm_unchanged noTag inputRead selectedArm accepted branch,
              decision, decisionType, name, tag, fields, steps, decide,
              fun hit => selectedArm (actual.trans hit)⟩
  next => contradiction

theorem selectsAppend_sound {file : File} {f : FnDecl} {input selected : String}
    {env : List (String × Result)} {rows : List Result} {r : Result}
    (checked : selectsAppend file f input selected = true)
    (read : env.lookup input = some (.list rows))
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    r = .list rows ∨
      ∃ decision decisionType name fields rowValue rowType row,
        f.steps = [.bind name decisionType decision] ∧
        SourceEvaluates file true env decision decisionType.text (.tag selected fields) ∧
        appendedRow f.returnValue selected = some rowValue ∧
        file.listItem? f.result.text = some rowType ∧
        SourceEvaluates file true ((name.text, .tag selected fields) :: env) rowValue rowType row ∧
        r = .list (appendItem rows row) :=
  (selectsAppend_cases checked read run).imp And.left id

/-- A certified decision that always selects the append tag for these
inputs rules out the unchanged arm. -/
theorem selectsAppend_of_required_tag {file : File} {f : FnDecl} {input selected : String}
    {env : List (String × Result)} {rows : List Result} {r : Result}
    (checked : selectsAppend file f input selected = true)
    (read : env.lookup input = some (.list rows))
    (required : ∀ {decision decisionType name tag fields},
      f.steps = [.bind name decisionType decision] →
      SourceEvaluates file true env decision decisionType.text (.tag tag fields) →
      tag = selected)
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    ∃ decision decisionType name fields rowValue rowType row,
      f.steps = [.bind name decisionType decision] ∧
      SourceEvaluates file true env decision decisionType.text (.tag selected fields) ∧
      appendedRow f.returnValue selected = some rowValue ∧
      file.listItem? f.result.text = some rowType ∧
      SourceEvaluates file true ((name.text, .tag selected fields) :: env) rowValue rowType row ∧
      r = .list (appendItem rows row) := by
  rcases selectsAppend_cases checked read run with ⟨_, _, _, _, _, _, steps, actual, apart⟩ | appended
  · exact (apart (required steps actual)).elim
  · exact appended

/-- The branch proof needs a decision fact for the same row key the append
uses. An absent or differently keyed fact cannot discharge the premise. -/
theorem selectsAppend_preserves {file : File} {f : FnDecl} {input selected : String}
    {env : List (String × Result)} {rows : List Result} {r : Result} {key : Result → κ}
    (checked : selectsAppend file f input selected = true)
    (read : env.lookup input = some (.list rows)) (valid : Unique key rows)
    (rejects : ∀ {decision decisionType name fields rowValue rowType row},
      f.steps = [.bind name decisionType decision] →
      appendedRow f.returnValue selected = some rowValue →
      SourceEvaluates file true ((name.text, .tag selected fields) :: env) rowValue rowType row →
      (∃ old ∈ rows, key old = key row) →
      ¬ SourceEvaluates file true env decision decisionType.text (.tag selected fields))
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    ∃ result, r = .list result ∧ Unique key result := by
  rcases selectsAppend_sound checked read run with same | appended
  · exact ⟨rows, same, valid⟩
  · obtain ⟨_, _, _, _, _, _, row, steps, decision, written, _, added, returned⟩ := appended
    refine ⟨appendItem rows row, returned, append_after_selection valid decision ?_⟩
    exact fun old member same => rejects steps written added ⟨old, member, same⟩

end Buttermilk.KeyedUniqueness
