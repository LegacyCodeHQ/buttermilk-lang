import Buttermilk.KeyedUniqueness
import Buttermilk.KeyedDisjointness
import Buttermilk.RelationalGuards

/-! Recognize a filter that removes every matching key, rather than merely
producing a sublist. The certificate exposes the exact key and row field
compared by the source fold. -/

namespace Buttermilk.KeyedErasure

open Verification (projectNames)

structure Plan where
  input : Name
  needle : Name
  field : Name

def keyMatches (field : Name) (needle row : Result) : Bool :=
  (row.project [field]).any (fun key => Op.test .equal key needle)

private def turnChecks (file : File) (listType itemType : String)
    (item acc : Name) (plan : Plan) (body : ConditionalBranch Value) : Bool :=
  match body.result with
  | .ifValue op (.path row [field]) (.path needle []) operandType
      yes no _ =>
    match yes.result, no.result with
    | .path keep [], .listAppend (.path kept []) (.path copy []) _ receiver =>
      op.op == .equal && row.text == item.text && field.text == plan.field.text &&
      needle.text == plan.needle.text && keep.text == acc.text && kept.text == acc.text &&
      copy.text == item.text && receiver == listType &&
      (body.steps.getD []).isEmpty && (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty &&
      (choiceOf? file operandType needle.text).isNone &&
      (choiceOf? file listType acc.text).isNone &&
      (choiceOf? file itemType item.text).isNone
    | _, _ => false
  | _ => false

private theorem turn_sound {file : File} {item acc : Name} {listType itemType : String}
    {plan : Plan} {body : ConditionalBranch Value} {env : List (String × Result)} {row needle : Result}
    {kept : List Result} {r : Result}
    (listed : file.listItem? listType = some itemType)
    (rowBound : env.lookup item.text = some row)
    (accBound : env.lookup acc.text = some (.list kept))
    (needleBound : env.lookup plan.needle.text = some needle)
    (checked : turnChecks file listType itemType item acc plan body = true)
    (run : SourceEvaluatesBody file true env (body.steps.getD []) body.result listType r) :
    r = .list (if keyMatches plan.field needle row then kept else appendItem kept row) := by
  unfold turnChecks at checked
  split at checked
  next op rowName field needleName operandType yes no position bodyResult =>
    split at checked
    next keep keptName copy appendName receiver yesResult noResult =>
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, List.isEmpty_iff,
        Option.isNone_iff_eq_none] at checked
      obtain ⟨opEq, rowEq, fieldEq, needleEq, keepEq, keptEq, copyEq, sameType, steps, yesSteps, noSteps,
        noNeedleTag, noAccTag, noItemTag⟩ := checked
      rw [steps, bodyResult] at run
      cases run with
      | ret ev =>
        cases ev with
        | ifValue _ lhs rhs branch =>
          have projected {compared : Result}
              (eval : SourceEvaluates file true env (.path rowName [field]) operandType compared) :
              row.project [field] = some compared := by
            cases eval with
            | param _ found projected _ =>
              rw [rowEq, rowBound] at found
              cases found
              exact projected
            | value _ missing _ _ _ _ => rw [rowEq, rowBound] at missing; contradiction
          have key := projected lhs
          have value := KeyedUniqueness.boundPath noNeedleTag (needleEq.symm ▸ needleBound) rhs
          rw [projectNames (b := [plan.field]) (by simp [fieldEq])] at key
          simp only [keyMatches, key, Option.any_some]
          simp only [opEq, value] at branch
          split
          next same =>
            simp only [same, ite_true, yesSteps, yesResult] at branch
            cases branch with
            | ret ev => exact KeyedUniqueness.boundPath (keepEq.symm ▸ noAccTag) (keepEq.symm ▸ accBound) ev
          next different =>
            simp only [different, Bool.false_eq_true, ↓reduceIte, noSteps, noResult] at branch
            cases branch with
            | ret ev =>
              subst receiver
              cases ev with
              | listAppend typed before added =>
                rw [listed] at typed
                cases typed
                have original := KeyedUniqueness.boundPath (keptEq.symm ▸ noAccTag) (keptEq.symm ▸ accBound) before
                have copied := KeyedUniqueness.boundPath (copyEq.symm ▸ noItemTag) (copyEq.symm ▸ rowBound) added
                simp [Result.list.inj original, copied]
    next => contradiction
  next => contradiction

private theorem fold_sound {file : File} {item acc : Name} {listType itemType : String}
    {plan : Plan} {body : ConditionalBranch Value} {env : List (String × Result)} {needle : Result}
    {rows kept : List Result} {r : Result}
    (listed : file.listItem? listType = some itemType)
    (different : item.text ≠ acc.text)
    (needleItem : plan.needle.text ≠ item.text)
    (needleAcc : plan.needle.text ≠ acc.text)
    (needleBound : env.lookup plan.needle.text = some needle)
    (checked : turnChecks file listType itemType item acc plan body = true)
    (run : SourceEvaluatesFor file true env item.text acc.text body listType (.items rows) (.list kept) r) :
    r = .list (kept ++ rows.filter (fun row => !keyMatches plan.field needle row)) := by
  induction rows generalizing kept r with
  | nil =>
    cases run with
    | done => simp
    | next advance => simp [ForCursor.advance] at advance
  | cons row rest ih =>
    cases run with
    | done advance => simp [ForCursor.advance] at advance
    | next advance turn tail =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
      obtain ⟨rfl, rfl⟩ := advance
      have eq := turn_sound (row := row) (kept := kept) (needle := needle)
        listed
        (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different])
        (by simp)
        (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr needleItem,
          beq_eq_false_iff_ne.mpr needleAcc, needleBound]) checked turn
      rw [eq] at tail
      by_cases hm : keyMatches plan.field needle row = true
      · simp only [hm, ite_true] at tail
        simpa [List.filter_cons, hm] using ih tail
      · simp only [hm] at tail
        simpa [List.filter_cons, hm, appendItem, List.append_assoc] using ih tail

def checks (file : File) (f : FnDecl) (plan : Plan) : Bool :=
  match f.steps, f.returnValue with
  | [], .forValue item (.path input []) listType acc (.list [] _) body _ =>
    (file.listItem? listType).any fun itemType =>
      input.text == plan.input.text && listType == f.result.text &&
      (choiceOf? file listType input.text).isNone &&
      item.text != acc.text && plan.needle.text != item.text && plan.needle.text != acc.text &&
      turnChecks file listType itemType item acc plan body
  | _, _ => false

theorem checks_sound {file : File} {f : FnDecl} {plan : Plan} {env : List (String × Result)}
    {rows : List Result} {needle r : Result}
    (checked : checks file f plan = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (key : env.lookup plan.needle.text = some needle)
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    r = .list (rows.filter (fun row => !keyMatches plan.field needle row)) := by
  unfold checks at checked
  split at checked
  next item inputName listType acc init body position steps value =>
    obtain ⟨itemType, listed, recognized⟩ := (Option.any_eq_true ..).mp checked
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at recognized
    obtain ⟨sameInput, resultType, plain, different, needleItem, needleAcc, turn⟩ := recognized
    rw [steps, value, ← resultType] at run
    cases run with
    | ret ev =>
      cases ev with
      | forValue _ collection cursor initial folded =>
        have known := KeyedUniqueness.boundPath plain (sameInput.symm ▸ input) collection
        cases known
        simp [ForCursor.ofResult] at cursor
        subst cursor
        cases initial with
        | list items =>
          cases items
          simpa using fold_sound listed different needleItem needleAcc key turn folded
  next => contradiction

/-- A certified integer-key filter both preserves row membership and excludes
every occurrence of the particular tested key. -/
theorem checks_excludes_int {file : File} {f : FnDecl} {plan : Plan} {env : List (String × Result)}
    {rows : List Result} {needle : Int} {r : Result}
    (checked : checks file f plan = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (key : env.lookup plan.needle.text = some (.number needle))
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    ∃ kept, r = .list kept ∧ kept.Sublist rows ∧
      KeyedDisjointness.Absent (fun row => row.project [plan.field]) (some (.number needle)) kept := by
  refine ⟨_, checks_sound checked input key run, List.filter_sublist, ?_⟩
  intro row member same
  have condition := (List.mem_filter.mp member).2
  simp [keyMatches, same, Op.test] at condition

/-- A recognized erasure uses up at least one row when its integer key is
present. Other occurrences of the key may be removed in the same turn. -/
theorem checks_shortens_int {file : File} {f : FnDecl} {plan : Plan} {env : List (String × Result)}
    {rows : List Result} {needle : Int} {selected r : Result}
    (checked : checks file f plan = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (key : env.lookup plan.needle.text = some (.number needle))
    (present : selected ∈ rows) (matching : selected.project [plan.field] = some (.number needle))
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) :
    ∃ kept, r = .list kept ∧ kept.length < rows.length := by
  obtain ⟨kept, result, sublist, absent⟩ := checks_excludes_int checked input key run
  refine ⟨kept, result, Nat.lt_of_le_of_ne sublist.length_le ?_⟩
  intro lengths
  have unchanged := sublist.length_eq.mp lengths
  exact absent selected (unchanged.symm ▸ present) matching

/-- A checked source filter supplies an erase step for cross-list proof
tracking. Only the key whose value was compared at runtime may be erased. -/
theorem checks_covers_int [DecidableEq KeyName] {file : File} {f : FnDecl}
    {plan : Plan} {env : List (String × Result)} {rows : List Result} {needle : Int} {r : Result}
    {s : KeyedDisjointness.Summary KeyName} {read : KeyName → Option Result}
    {initial : List (Option Result)} {name : KeyName}
    (checked : checks file f plan = true)
    (input : env.lookup plan.input.text = some (.list rows))
    (key : env.lookup plan.needle.text = some (.number needle))
    (keyName : read name = some (.number needle))
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r)
    (covered : s.Covers read initial (rows.map fun row => row.project [plan.field])) :
    ∃ kept, r = .list kept ∧
      (s.step (.erase name)).Covers read initial (kept.map fun row => row.project [plan.field]) := by
  obtain ⟨kept, eq, sub, absent⟩ := checks_excludes_int checked input key run
  refine ⟨kept, eq, KeyedDisjointness.Summary.covers_erase covered name (sub.map _) ?_⟩
  intro value member
  obtain ⟨row, present, rfl⟩ := List.mem_map.mp member
  rw [keyName]
  exact absent row present

end Buttermilk.KeyedErasure
