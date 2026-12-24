import Std

/-! Disjointness relates keys across two collections, independently of
duplicates within either collection and of the payload types. -/

namespace Buttermilk.KeyedDisjointness

variable {α β κ : Type} {leftKey : α → κ} {rightKey : β → κ}

def Absent (key : α → κ) (id : κ) (rows : List α) : Prop :=
  ∀ row ∈ rows, key row ≠ id

def Disjoint (leftKey : α → κ) (rightKey : β → κ)
    (left : List α) (right : List β) : Prop :=
  ∀ row ∈ left, Absent rightKey (leftKey row) right

instance [DecidableEq κ] (key : α → κ) (id : κ) (rows : List α) :
    Decidable (Absent key id rows) :=
  decidable_of_iff (rows.all fun row => decide (key row ≠ id)) (by simp [Absent, List.all_eq_true])

instance [DecidableEq κ] (leftKey : α → κ) (rightKey : β → κ) (left : List α) (right : List β) :
    Decidable (Disjoint leftKey rightKey left right) :=
  decidable_of_iff (left.all fun row => decide (Absent rightKey (leftKey row) right)) (by
    simp [Disjoint, List.all_eq_true])

theorem symm {left : List α} {right : List β} :
    Disjoint leftKey rightKey left right → Disjoint rightKey leftKey right left :=
  fun valid b hb a ha equal => valid a ha b hb equal.symm

theorem of_sublists {left updatedLeft : List α} {right updatedRight : List β}
    (valid : Disjoint leftKey rightKey left right)
    (keptLeft : updatedLeft.Sublist left) (keptRight : updatedRight.Sublist right) :
    Disjoint leftKey rightKey updatedLeft updatedRight :=
  fun a ha b hb => valid a (keptLeft.subset ha) b (keptRight.subset hb)

theorem absent_of_present {left : List α} {right : List β} {row : α}
    (valid : Disjoint leftKey rightKey left right) (member : row ∈ left) :
    Absent rightKey (leftKey row) right :=
  valid row member

theorem append_preserves {left : List α} {right : List β} {row : α}
    (valid : Disjoint leftKey rightKey left right)
    (fresh : Absent rightKey (leftKey row) right) :
    Disjoint leftKey rightKey (left ++ [row]) right := by
  intro a member
  rcases List.mem_append.mp member with old | added
  · exact valid a old
  · simpa using (List.mem_singleton.mp added) ▸ fresh

def dropKey [DecidableEq κ] (key : α → κ) (id : κ) (rows : List α) : List α :=
  rows.filter fun row => decide (key row ≠ id)

theorem dropKey_absent [DecidableEq κ] (key : α → κ) (id : κ) (rows : List α) :
    Absent key id (dropKey key id rows) := by
  intro row member
  exact of_decide_eq_true (List.mem_filter.mp member).2

theorem dropKey_sublist [DecidableEq κ] (key : α → κ) (id : κ) (rows : List α) :
    (dropKey key id rows).Sublist rows :=
  List.filter_sublist

theorem append_after_drop [DecidableEq κ] {left : List α} {right : List β}
    (valid : Disjoint leftKey rightKey left right) (row : α) :
    Disjoint leftKey rightKey (left ++ [row]) (dropKey rightKey (leftKey row) right) :=
  append_preserves
    (of_sublists valid (List.Sublist.refl _) (dropKey_sublist _ _ _))
    (dropKey_absent _ _ _)

/-- The key's name denotes the same input or local value wherever it is used.
Different names can denote equal keys. -/
inductive Edit (Name : Type) where
  | erase (name : Name)
  | add (name : Name)

structure Summary (Name : Type) where
  erased : List Name := []
  added : List Name := []

def Summary.step [DecidableEq Name] (s : Summary Name) (edit : Edit Name) : Summary Name :=
  match edit with
  | .erase n => ⟨n :: s.erased, s.added.filter (· ≠ n)⟩
  | .add n => { s with added := n :: s.added }

/-- A description of keys that can remain in a list after the edits.
An optional append can be recorded as an add. -/
def Summary.Covers (s : Summary Name) (read : Name → κ)
    (initial result : List κ) : Prop :=
  ∀ key ∈ result,
    (key ∈ initial ∧ ∀ name ∈ s.erased, key ≠ read name) ∨
    ∃ name ∈ s.added, key = read name

theorem Summary.covers_initial (read : Name → κ) (initial : List κ) :
    ({} : Summary Name).Covers read initial initial := by
  intro key member
  exact Or.inl ⟨member, by simp⟩

theorem Summary.covers_erase [DecidableEq Name]
    {s : Summary Name} {read : Name → κ} {initial result after : List κ}
    (covered : s.Covers read initial result) (name : Name)
    (kept : after.Sublist result) (absent : Absent id (read name) after) :
    (s.step (.erase name)).Covers read initial after := by
  intro key member
  have old := kept.subset member
  have different := absent key member
  rcases covered key old with ⟨original, retained⟩ | ⟨label, added, keyEq⟩
  · refine Or.inl ⟨original, ?_⟩
    intro removed inErased
    rcases List.mem_cons.mp inErased with rfl | prior
    · exact different
    · exact retained _ prior
  · have apart : label ≠ name := fun same => different (same ▸ keyEq)
    exact Or.inr ⟨label, List.mem_filter.mpr ⟨added, decide_eq_true apart⟩, keyEq⟩

theorem Summary.covers_add [DecidableEq Name]
    {s : Summary Name} {read : Name → κ} {initial result after : List κ}
    (covered : s.Covers read initial result) (name : Name)
    (possible : ∀ key ∈ after, key ∈ result ∨ key = read name) :
    (s.step (.add name)).Covers read initial after := by
  intro key member
  rcases possible key member with prior | rfl
  · rcases covered key prior with old | ⟨label, found, same⟩
    · exact Or.inl old
    · exact Or.inr ⟨label, List.mem_cons_of_mem _ found, same⟩
  · exact Or.inr ⟨name, by simp [Summary.step], rfl⟩

/-- Evidence about the original lists and possible additions for one return path. -/
structure Path (Name : Type) where
  left : Summary Name
  right : Summary Name
  presentLeft : List Name := []
  presentRight : List Name := []

def Path.check [DecidableEq Name] (p : Path Name) : Bool :=
  p.left.added.all (fun n => decide (n ∈ p.presentLeft ∨ n ∈ p.right.erased)) &&
  p.right.added.all (fun n => decide (n ∈ p.presentRight ∨ n ∈ p.left.erased)) &&
  p.left.added.all fun l => p.right.added.all fun r =>
    decide ((l ∈ p.presentLeft ∧ r ∈ p.presentRight) ∨
      (l ∈ p.presentRight ∧ r ∈ p.presentLeft))

theorem Path.check_sound [DecidableEq Name] {p : Path Name} {read : Name → κ}
    {left right leftAfter rightAfter : List κ}
    (checked : p.check = true) (prior : Disjoint id id left right)
    (onLeft : ∀ n ∈ p.presentLeft, read n ∈ left)
    (onRight : ∀ n ∈ p.presentRight, read n ∈ right)
    (leftKeys : p.left.Covers read left leftAfter) (rightKeys : p.right.Covers read right rightAfter) :
    Disjoint id id leftAfter rightAfter := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨leftOrigin, rightOrigin⟩, opposite⟩ := checked
  intro l hl r hr equal
  change r = l at equal
  subst r
  rcases leftKeys l hl with ⟨leftMember, leftKept⟩ | ⟨leftName, leftNew, leftEq⟩ <;>
    rcases rightKeys l hr with ⟨rightMember, rightKept⟩ | ⟨rightName, rightNew, rightEq⟩
  · exact prior l leftMember l rightMember rfl
  · rcases rightOrigin rightName rightNew with present | erased
    · exact prior l leftMember (read rightName) (onRight _ present) rightEq.symm
    · exact leftKept _ erased rightEq
  · rcases leftOrigin leftName leftNew with present | erased
    · exact prior (read leftName) (onLeft _ present) l rightMember leftEq
    · exact rightKept _ erased leftEq
  · rcases opposite leftName leftNew rightName rightNew with ⟨fromLeft, fromRight⟩ | ⟨fromRight, fromLeft⟩
    · exact prior (read leftName) (onLeft _ fromLeft) (read rightName) (onRight _ fromRight)
        (rightEq.symm.trans leftEq)
    · exact prior (read rightName) (onLeft _ fromLeft) (read leftName) (onRight _ fromRight)
        (leftEq.symm.trans rightEq)

end Buttermilk.KeyedDisjointness
