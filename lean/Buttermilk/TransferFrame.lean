import Buttermilk.KeyedErasure

/-! Compose exact transfers while retaining their order and full payloads. -/

namespace Buttermilk.Verification.TransferFrame

structure Entry where
  key : Int
  row : Result
  deriving DecidableEq, Repr

def removeKey (field : Name) (rows : List Result) (key : Int) : List Result :=
  rows.filter fun row => !KeyedErasure.keyMatches field (.number key) row

def replay (field : Name) (rows : List Result) (keys : List Int) : List Result :=
  keys.foldl (removeKey field) rows

/-- Replaying a sequence of removals is a single stable filter on the
original rows. -/
theorem replay_eq_filter (field : Name) (rows : List Result) (keys : List Int) :
    replay field rows keys =
      rows.filter (fun row => !keys.any (fun key => KeyedErasure.keyMatches field (.number key) row)) := by
  induction keys generalizing rows with
  | nil =>
    change rows = rows.filter (fun _ => true)
    induction rows with
    | nil => rfl
    | cons row rest ih => simpa [List.filter_cons] using congrArg (row :: ·) ih
  | cons head tail ih =>
    change replay field (removeKey field rows head) tail = _
    rw [ih]
    simp [removeKey, List.filter_filter, Bool.not_or, Bool.and_comm]

structure Lanes where
  confirmed : List Result
  waiting : List Result
  deriving DecidableEq, Repr

/-- A paired update has either no effect or one exact transfer. -/
inductive Step (field : Name) : Lanes → Lanes → Option Entry → Prop where
  | stay (before : Lanes) : Step field before before none
  | transfer {before : Lanes} {added : Entry}
      (member : added.row ∈ before.waiting)
      (key : added.row.project [field] = some (.number added.key)) :
      Step field before ⟨appendItem before.confirmed added.row, removeKey field before.waiting added.key⟩
        (some added)

structure Frame (field : Name) (initial final : Lanes) (entries : List Entry) : Prop where
  confirmed : final.confirmed = initial.confirmed ++ entries.map Entry.row
  waiting : final.waiting = replay field initial.waiting (entries.map Entry.key)
  exactKeys : ∀ entry ∈ entries, entry.row.project [field] = some (.number entry.key)

theorem Frame.initial (field : Name) (lanes : Lanes) : Frame field lanes lanes [] := by
  constructor <;> simp [replay]

theorem Frame.advance {field : Name} {initial current next : Lanes}
    {entries : List Entry} {edit : Option Entry}
    (held : Frame field initial current entries) (turn : Step field current next edit) :
    Frame field initial next (entries ++ edit.toList) := by
  cases turn with
  | stay => simpa using held
  | transfer member accepted =>
    constructor
    · simp [appendItem, held.confirmed, List.append_assoc]
    · simp [held.waiting, replay, List.foldl_append]
    · intro entry member
      rcases List.mem_append.mp member with prior | latest
      · exact held.exactKeys entry prior
      · simp only [Option.toList_some, List.mem_singleton] at latest
        exact latest ▸ accepted

/-- Given the exact effects of a turn on two projected lists, their relationship
holds after any number of iterations of the source interpreter. -/
theorem fold {file : File} {env : List (String × Result)} {item accumulator type : String}
    {body : ConditionalBranch Value} {field : Name} {cursor : ForCursor} {seed result : Result}
    {initial : Lanes} (observes : Result → Lanes → Prop) (start : observes seed initial)
    (turn : ∀ {opportunity state next before}, observes state before →
      SourceEvaluatesBody file true ((accumulator, state) :: (item, opportunity) :: env)
        (body.steps.getD []) body.result type next →
      ∃ after edit, observes next after ∧ Step field before after edit)
    (run : SourceEvaluatesFor file true env item accumulator body type cursor seed result) :
    ∃ final entries, observes result final ∧ Frame field initial final entries := by
  exact run.keeps (holds := fun state =>
    ∃ lanes entries, observes state lanes ∧ Frame field initial lanes entries)
    (fun ⟨before, entries, observed, held⟩ executed => by
      obtain ⟨after, edit, saw, exactEdit⟩ := turn observed executed
      exact ⟨after, entries ++ edit.toList, saw, held.advance exactEdit⟩)
    ⟨initial, [], start, Frame.initial field initial⟩

/-- Reading the keys of the newly confirmed suffix gives exactly the keys
used by the replay on the waiting list. -/
theorem Frame.report {field : Name} {initial final : Lanes} {entries : List Entry}
    (held : Frame field initial final entries) :
    (final.confirmed.drop initial.confirmed.length).map (·.project [field]) =
      entries.map (fun entry => some (.number entry.key)) := by
  rw [held.confirmed]
  simp only [List.drop_left, List.map_map]
  apply List.map_congr_left
  intro entry member
  exact held.exactKeys entry member

/-- Remove every row whose key occurs in the report, preserving the relative
order and full value of each surviving row. -/
def removeReported (field : Name) (rows reported : List Result) : List Result :=
  rows.filter fun row => !reported.any (fun key => KeyedErasure.keyMatches field key row)

/-- An evaluated report that matches the newly confirmed suffix determines
the exact waiting-list remainder. -/
theorem Frame.waiting_from_report {field : Name} {initial final : Lanes} {entries : List Entry}
    {reported : List Result} (held : Frame field initial final entries)
    (readsSuffix : reported.map some =
      (final.confirmed.drop initial.confirmed.length).map (·.project [field])) :
    final.waiting = removeReported field initial.waiting reported := by
  have keys : reported.map some = (entries.map fun entry => Result.number entry.key).map some := by
    simpa only [List.map_map, Function.comp_def] using readsSuffix.trans held.report
  have actual : reported = entries.map fun entry => Result.number entry.key :=
    (List.map_inj_right (fun _ _ same => Option.some.inj same)).mp keys
  rw [held.waiting, replay_eq_filter, actual]
  simp [removeReported, List.any_map, Function.comp_def]

end Buttermilk.Verification.TransferFrame
