import Buttermilk.TransferFrame
import Buttermilk.KeyedListEdit
import Buttermilk.RankedListDrain

/-! Certify a fold that removes each reported key from the original list. -/

namespace Buttermilk.Verification.KeyedReplay

open RelationalGuards (Path)

private def removes (field : Name) (rows : List Result) (key : Result) : List Result :=
  rows.filter fun row => !KeyedErasure.keyMatches field key row

private theorem replay_eq_removeReported (field : Name) (rows keys : List Result) :
    keys.foldl (removes field) rows = TransferFrame.removeReported field rows keys := by
  induction keys generalizing rows with
  | nil =>
    change rows = rows.filter (fun _ => true)
    induction rows with
    | nil => rfl
    | cons row rest ih => simpa [List.filter_cons] using congrArg (row :: ·) ih
  | cons key rest ih =>
    change rest.foldl (removes field) (removes field rows key) = _
    rw [ih]
    simp [TransferFrame.removeReported, removes, List.filter_filter, Bool.not_or, Bool.and_comm]

private def checksTurn (file : File) (field : Name) (type : String) (value : Value)
    (item acc : Name) : Bool :=
  (KeyedListEdit.certifyExact file field type value).any fun effect =>
    effect.val.erased && decide (effect.val.input = ⟨acc.text, []⟩) &&
      decide (effect.val.key = ⟨item.text, []⟩)

private theorem turn_sound {file : File} {field : Name} {type : String} {value : Value}
    {item acc : Name} {env : List (String × Result)} {key result : Result} {rows : List Result}
    (checked : checksTurn file field type value item acc = true)
    (prior : env.lookup acc.text = some (.list rows)) (selected : env.lookup item.text = some key)
    (run : SourceEvaluates file true env value type result) :
    result = .list (removes field rows key) := by
  obtain ⟨effect, _, check⟩ := (Option.any_eq_true ..).mp checked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨erased, list⟩, needle⟩ := check
  have exactEdit := effect.property env result rows
    (by simp [needle, selected]) (by simp [list, Path.read, prior, Path.names, Result.project]) run
  simp only [erased, ↓reduceIte, needle, Path.read, selected, Option.bind_some, Path.names, List.map_nil,
    Result.project, Option.some.injEq] at exactEdit
  obtain ⟨n, rfl, output⟩ := exactEdit
  exact output

private theorem loop_sound {file : File} {field : Name} {type : String}
    {item acc : Name} {env : List (String × Result)} {body : ConditionalBranch Value}
    {keys rows : List Result} {result : Result}
    (distinct : item.text ≠ acc.text)
    (empty : body.steps.getD [] = [])
    (checked : checksTurn file field type body.result item acc = true)
    (run : SourceEvaluatesFor file true env item.text acc.text body type (.items keys) (.list rows) result) :
    result = .list (keys.foldl (removes field) rows) := by
  induction keys generalizing rows with
  | nil =>
    cases run with
    | done => rfl
    | next advanced => simp [ForCursor.advance] at advanced
  | cons key keys ih =>
    cases run with
    | done advanced => simp [ForCursor.advance] at advanced
    | next advanced turn remaining =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advanced
      obtain ⟨rfl, rfl⟩ := advanced
      rw [empty] at turn
      cases turn with
      | ret evaluated =>
        have removed := turn_sound checked (rows := rows) (key := key) (by simp)
          (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr distinct]) evaluated
        rw [removed] at remaining
        exact ih remaining

/-- The replay starts from the before-list argument and erases each key of the
report argument with the checked keyed filter. -/
def checks (file : File) (f : FnDecl) (field : Name) : Bool :=
  match f.params, f.steps, f.returnValue with
  | [before, report], [], .forValue item (.path input []) ty acc (.path initial []) body _ =>
    input.text == report.name.text && initial.text == before.name.text &&
    before.name.text != report.name.text && item.text != acc.text &&
    (choiceOf? file ty input.text).isNone && (choiceOf? file f.result.text initial.text).isNone &&
    (body.steps.getD []).isEmpty && checksTurn file field f.result.text body.result item acc
  | _, _, _ => false

theorem checks_sound {file : File} {f : FnDecl} {field : Name} {rows keys : List Result} {result : Result}
    (checked : checks file f field = true)
    (run : SourceEvaluatesBody file true (bindParams f.params [.list rows, .list keys])
      f.steps f.returnValue f.result.text result) :
    result = .list (TransferFrame.removeReported field rows keys) := by
  unfold checks at checked
  split at checked
  next before report item input ty acc initial body pos params steps ret =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne,
      Option.isNone_iff_eq_none, List.isEmpty_iff] at checked
    obtain ⟨inputName, seedName, distinct, apart, plainKeys, plainSeed, empty, turn⟩ := checked
    rw [steps, ret] at run
    cases run with
    | ret evaluated =>
      cases evaluated with
      | forValue _ fromReport cursor seed folded =>
        have keysRead := KeyedUniqueness.boundPath plainKeys (value := .list keys)
          (by simp [inputName, params, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm distinct)]) fromReport
        have rowsRead := KeyedUniqueness.boundPath plainSeed (value := .list rows)
          (by simp [seedName, params, bindParams]) seed
        rw [keysRead, ForCursor.ofResult, Option.some.injEq] at cursor
        subst_vars
        simpa [replay_eq_removeReported] using loop_sound apart empty turn folded
  next => contradiction

/-- Read the keyed filter's compared field from the replay turn. -/
def keyFor (file : File) (f : FnDecl) : Option Name := do
  let .forValue _ _ _ _ _ body _ := f.returnValue | none
  let .call erase _ := body.result | none
  let fn ← file.fnNamed? erase.text
  RankedListDrain.erasedField fn

end Buttermilk.Verification.KeyedReplay
