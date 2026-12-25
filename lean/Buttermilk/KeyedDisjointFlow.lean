import Buttermilk.KeyedListEdit

/-! Track each list's origin and keyed edits through immutable bindings, then
check both resulting list fields together on each return path. -/

namespace Buttermilk.KeyedDisjointFlow

open Verification
open RelationalGuards (Path Path.read Path.names)
open KeyedDisjointness (Summary Edit)
open KeyedListEdit (rowKey)

inductive Side where
  | left | right
  deriving DecidableEq

structure Info where
  side : Side
  summary : Summary Path

abbrev Bindings := List (Path × Info)

structure State where
  locals : List String
  lists : Bindings

structure Model (field : Name) (base : Side → List (Option Result)) (s : State) (env : Env) : Prop where
  localRead : ∀ name ∈ s.locals, (env.lookup name).isSome
  listRead : ∀ addr entry, s.lists.lookup addr = some entry →
    addr.root ∈ s.locals ∧
    (∀ k ∈ entry.summary.added ++ entry.summary.erased, k.root ∈ s.locals) ∧
    ∃ rows, addr.read env = some (.list rows) ∧
      entry.summary.Covers (·.read env) (base entry.side) (rows.map (rowKey field))

private def path (name : Name) (parts : List Name) : Path :=
  ⟨name.text, parts.map Name.text⟩

private theorem Model.shift {field : Name} {base : Side → List (Option Result)} {s : State}
    {env : Env} (held : Model field base s env) {name : Name} {r : Result}
    (fresh : name.text ∉ s.locals) :
    Model field base { s with locals := name.text :: s.locals } ((name.text, r) :: env) := by
  have apart : ∀ name' ∈ s.locals, (name' == name.text) = false :=
    fun _ member => beq_eq_false_iff_ne.mpr (fun same => fresh (same ▸ member))
  constructor
  · intro name' member
    rcases List.mem_cons.mp member with rfl | prior
    · simp
    · simpa [List.lookup_cons, apart _ prior] using held.localRead _ prior
  · intro addr entry found
    obtain ⟨scope, keys, rows, read, covers⟩ := held.listRead addr entry found
    refine ⟨List.mem_cons_of_mem _ scope, fun k mem => List.mem_cons_of_mem _ (keys k mem), rows,
      by simpa [Path.read, List.lookup_cons, apart _ scope] using read, ?_⟩
    have stable : ∀ k ∈ entry.summary.added ++ entry.summary.erased,
        k.read ((name.text, r) :: env) = k.read env := by
      intro k mem
      simp [Path.read, List.lookup_cons, apart _ (keys k mem)]
    intro key mem
    rcases covers key mem with ⟨initial, survives⟩ | ⟨k, inserted, same⟩
    · exact Or.inl ⟨initial, fun k erased => by dsimp only; rw [stable k (List.mem_append_right _ erased)]; exact survives k erased⟩
    · exact Or.inr ⟨k, inserted, by dsimp only; rwa [stable k (List.mem_append_left _ inserted)]⟩

private def summarize (file : File) (field : Name) (s : State) (type : String) (value : Value) :
    Option Info :=
  match value with
  | .path root parts => do
    if (choiceOf? file type root.text).isNone then s.lists.lookup (path root parts) else none
  | _ => do
    let edit ← KeyedListEdit.certify file field type value
    let entry ← s.lists.lookup edit.val.input
    if edit.val.key.root ∈ s.locals then
      some {entry with summary := entry.summary.step edit.val.edit}
    else none

private theorem summarize_sound {file : File} {field : Name} {s : State} {base : Side → List (Option Result)}
    {type : String} {value : Value} {r : Result} {env : Env} {entry : Info}
    (held : Model field base s env)
    (recognized : summarize file field s type value = some entry)
    (run : SourceEvaluates file true env value type r) :
    (∀ k ∈ entry.summary.added ++ entry.summary.erased, k.root ∈ s.locals) ∧
    ∃ rows, r = .list rows ∧ entry.summary.Covers (·.read env) (base entry.side) (rows.map (rowKey field)) := by
  unfold summarize at recognized
  split at recognized
  next root parts =>
    split at recognized <;> try contradiction
    rename_i plain
    obtain ⟨_, keyScope, rows, read, covers⟩ := held.listRead _ _ recognized
    have actual := RelationalGuards.read_evaluated_path (suffix := []) (Option.isNone_iff_eq_none.mp plain)
      (by simpa [path] using read) run
    exact ⟨keyScope, rows, by simpa [Result.project] using actual, covers⟩
  all_goals
    try contradiction
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at recognized
    obtain ⟨effect, _, old, found, exactEntry⟩ := recognized
    split at exactEntry <;> try contradiction
    rename_i needed
    cases exactEntry
    obtain ⟨_, existing, rows, read, covered⟩ := held.listRead _ _ found
    have derived := effect.property env r rows (held.localRead _ needed) read run old.summary _ covered
    refine ⟨?_, derived⟩
    intro k member
    cases erase : effect.val.erased <;>
      simp only [KeyedListEdit.Effect.edit, erase, Bool.false_eq_true, ↓reduceIte,
        Summary.step, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq] at member
    · rcases member with (rfl | prior) | prior
      · exact needed
      · exact existing _ (List.mem_append_left _ prior)
      · exact existing _ (List.mem_append_right _ prior)
    · rcases member with ⟨prior, _⟩ | rfl | prior
      · exact existing _ (List.mem_append_left _ prior)
      · exact needed
      · exact existing _ (List.mem_append_right _ prior)

private def bind (file : File) (field : Name) (s : State) (name type : Name) (v : Value) : State :=
  ⟨name.text :: s.locals,
    match summarize file field s type.text v with
    | none => s.lists
    | some entry => (path name [], entry) :: s.lists⟩

private theorem bind_sound {file : File} {field : Name} {base : Side → List (Option Result)} {s : State}
    {env : Env} {name type : Name} {v : Value} {r : Result}
    (held : Model field base s env) (fresh : name.text ∉ s.locals)
    (run : SourceEvaluates file true env v type.text r) :
    Model field base (bind file field s name type v) ((name.text, r) :: env) := by
  unfold bind
  cases h : summarize file field s type.text v
  · exact held.shift fresh
  · rename_i entry
    obtain ⟨keyScope, rows, eq, covered⟩ := summarize_sound held h run
    have shifted := held.shift (r := r) fresh
    constructor
    · exact shifted.localRead
    · intro addr info found
      simp only [List.lookup_cons] at found
      split at found
      · rename_i same
        have addrEq := beq_iff_eq.mp same
        cases found
        subst addr
        refine ⟨by simp [path], fun k member => List.mem_cons_of_mem _ (keyScope k member), rows,
          by simp [path, Path.read, Path.names, Result.project, eq], ?_⟩
        have stable : ∀ k ∈ entry.summary.added ++ entry.summary.erased,
            k.read ((name.text, r) :: env) = k.read env := by
          intro k mem
          have apart : (k.root == name.text) = false :=
            beq_eq_false_iff_ne.mpr (fun eq => fresh (eq ▸ keyScope k mem))
          simp [Path.read, List.lookup_cons, apart]
        intro key mem
        rcases covered key mem with ⟨initial, survives⟩ | ⟨k, inserted, same⟩
        · exact Or.inl ⟨initial, fun k erased => by dsimp only; rw [stable k (List.mem_append_right _ erased)]; exact survives k erased⟩
        · exact Or.inr ⟨k, inserted, by dsimp only; rwa [stable k (List.mem_append_left _ inserted)]⟩
      · exact shifted.listRead addr info found

private def finalList (file : File) (field : Name) (s : State) :
    (type : String) → (projection : List Name) → Value → Option Info
  | type, [], value => summarize file field s type value
  | type, next :: rest, .parts fields _ => do
    let (child, ty) ← RelationalGuards.fieldSite next fields (file.partTypes type)
    finalList file field s ty rest child
  | type, next :: rest, .path name parts =>
    if (choiceOf? file type name.text).isNone then s.lists.lookup (path name (parts ++ next :: rest))
    else none
  | _, _ :: _, _ => none

private theorem finalList_sound {file : File} {field : Name} {s : State} {base : Side → List (Option Result)}
    {type : String} {value : Value} {r : Result} {env : Env} {entry : Info}
    (held : Model field base s env)
    (recognized : finalList file field s type projection value = some entry)
    (run : SourceEvaluates file true env value type r) :
    ∃ rows, r.project projection = some (.list rows) ∧
      entry.summary.Covers (·.read env) (base entry.side) (rows.map (rowKey field)) := by
  induction projection generalizing type value r with
  | nil =>
    obtain ⟨_, rows, eq, covers⟩ := summarize_sound held recognized run
    exact ⟨rows, by simp [Result.project, eq], covers⟩
  | cons next rest ih =>
    cases value <;> simp only [finalList] at recognized <;> try contradiction
    case path name parts =>
      split at recognized <;> try contradiction
      rename_i plain
      obtain ⟨_, _, rows, read, covers⟩ := held.listRead _ _ recognized
      exact ⟨rows, RelationalGuards.read_evaluated_path (Option.isNone_iff_eq_none.mp plain) read run, covers⟩
    case parts fields pos =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at recognized
      obtain ⟨⟨child, ty⟩, found, inside⟩ := recognized
      cases run with
      | parts evaluated =>
        obtain ⟨element, read, eval⟩ := RelationalGuards.fieldSite_sound evaluated found
        obtain ⟨rows, nested, covers⟩ := ih inside eval
        exact ⟨rows, by simpa [Result.project, read] using nested, covers⟩

def checks (file : File) (field : Name) (left right : List Name) :
    Nat → State → String → List Step → Value → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, s, type, .bind name ty value :: rest, ret =>
    !s.locals.contains name.text &&
      checks file field left right fuel (bind file field s name ty value) type rest ret
  | _ + 1, _, _, _ :: _, _ => false
  | fuel + 1, s, type, [], ret =>
    match ret with
    | .ifValue _ _ _ _ yes no _ =>
      checks file field left right fuel s type (yes.steps.getD []) yes.result &&
      checks file field left right fuel s type (no.steps.getD []) no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm => checks file field left right fuel s type (arm.steps.getD []) arm.result
    | _ =>
      (finalList file field s type left ret).any fun l =>
        (finalList file field s type right ret).any fun r =>
          decide (l.side = .left ∧ r.side = .right) &&
            (⟨l.summary, r.summary, [], []⟩ : KeyedDisjointness.Path Path).check

theorem checks_sound {file : File} {field : Name} {left right : List Name}
    {base : Side → List (Option Result)} {s : State}
    {type : String} {value : Value} {steps : List Step} {r : Result} {env : Env} {fuel : Nat}
    (held : Model field base s env)
    (prior : KeyedDisjointness.Disjoint id id (base .left) (base .right))
    (recognized : checks file field left right fuel s type steps value = true)
    (run : SourceEvaluatesBody file true env steps value type r) :
    ∃ ls rs, r.project left = some (.list ls) ∧ r.project right = some (.list rs) ∧
      KeyedDisjointness.Disjoint id id (ls.map (rowKey field)) (rs.map (rowKey field)) := by
  induction fuel generalizing s type value steps r env with
  | zero => simp [checks] at recognized
  | succ fuel ih =>
    cases run with
    | bind evaluated rest =>
      simp only [checks, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at recognized
      exact ih (bind_sound held recognized.1 evaluated) recognized.2 rest
    | ret evaluated =>
      simp only [checks] at recognized
      split at recognized
      next op a b ty yes no pos =>
        simp only [Bool.and_eq_true] at recognized
        cases evaluated with
        | ifValue _ _ _ branch =>
          split at branch
          · exact ih held recognized.1 branch
          · exact ih held recognized.2 branch
      next subject arms pos =>
        simp only [List.all_eq_true] at recognized
        cases evaluated with
        | matchLocal _ _ arm branch =>
          exact ih held (recognized _ (List.mem_of_find?_eq_some arm)) branch
        | matchGlobal _ _ _ _ arm branch =>
          exact ih held (recognized _ (List.mem_of_find?_eq_some arm)) branch
      next =>
        obtain ⟨l, lRead, second⟩ := (Option.any_eq_true ..).mp recognized
        obtain ⟨r, rRead, ok⟩ := (Option.any_eq_true ..).mp second
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨ls, lsRead, lsCovered⟩ := finalList_sound held lRead evaluated
        obtain ⟨rs, rsRead, rsCovered⟩ := finalList_sound held rRead evaluated
        rw [ok.1.1] at lsCovered
        rw [ok.1.2] at rsCovered
        exact ⟨ls, rs, lsRead, rsRead,
          KeyedDisjointness.Path.check_sound ok.2 prior (by simp) (by simp) lsCovered rsCovered⟩

end Buttermilk.KeyedDisjointFlow
