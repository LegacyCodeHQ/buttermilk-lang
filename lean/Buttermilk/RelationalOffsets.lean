import Buttermilk.ParameterContracts
import Buttermilk.RelationalGuards

/-! Signed shifts used by relational return checks and helper contracts. -/
namespace Buttermilk.Verification.RelationalOffsets

inductive Offset where
  | none
  | term (subtract : Bool) (op : OpSym) (value : Value)

private def termBounds (scope : Scope) : Value → Option Bounds
  | .number text _ => text.toInt?.map fun n => ⟨n, n⟩
  | .path name [] => if name.text != "result" then (scope.lookup name.text).join else none
  | _ => none

def readTerm (env : Env) : Value → Option Int
  | .number text _ => text.toInt?
  | .path name [] =>
    if name.text != "result" then
      match env.lookup name.text with
      | some (.number n) => some n
      | _ => none
    else none
  | _ => none

def Offset.bounds (scope : Scope) : Offset → Option Bounds
  | .none => some ⟨0, 0⟩
  | .term subtract _ value =>
    (termBounds scope value).map fun b => if subtract then ⟨-b.hi, -b.lo⟩ else b

def Offset.read (env : Env) : Offset → Option Int
  | .none => some 0
  | .term subtract _ value => (readTerm env value).map fun n => if subtract then -n else n

def Offset.preserves (offset : Offset) (name : String) : Bool :=
  match offset with
  | .term _ _ (.path root []) => name != root.text
  | _ => true

theorem Offset.read_bind {offset : Offset} {env : Env} {name : String} {r : Result}
    (kept : offset.preserves name = true) :
    offset.read ((name, r) :: env) = offset.read env := by
  cases offset with
  | none => rfl
  | term sub op value =>
    cases value <;> try rfl
    rename_i root parts
    cases parts with
    | cons => rfl
    | nil =>
      have different : (root.text == name) = false := by
        simpa [Offset.preserves, BEq.comm, bne] using kept
      simp [Offset.read, readTerm, List.lookup_cons, different]

def Offset.apply (base : Value) : Offset → Value
  | .none => base
  | .term _ op value => .binary op base value

def splitRight : Value → Option (Name × List Name × Offset)
  | .path right parts => some (right, parts, .none)
  | .binary op (.path right parts) value =>
    if op.op == .plus || op.op == .minus then some (right, parts, .term (op.op == .minus) op value)
    else none
  | _ => none

theorem splitRight_details {rhs : Value} {right : Name} {parts : List Name} {offset : Offset}
    (parsed : splitRight rhs = some (right, parts, offset)) :
    rhs = offset.apply (.path right parts) ∧
      (∀ sub op value, offset = .term sub op value →
        (op.op = .minus ∧ sub = true) ∨ (op.op = .plus ∧ sub = false)) := by
  unfold splitRight at parsed
  split at parsed <;> try contradiction
  · cases parsed
    simp [Offset.apply]
  · split at parsed <;> try contradiction
    rename_i accepted
    cases parsed
    simp only [Bool.or_eq_true, beq_iff_eq] at accepted
    refine ⟨rfl, ?_⟩
    intro sub op value equal
    cases equal
    rcases accepted with plus | minus
    · exact Or.inr ⟨plus, by simp [plus]⟩
    · exact Or.inl ⟨minus, by simp [minus]⟩

theorem readTerm_details {env : Env} {value : Value} {k : Int}
    (known : readTerm env value = some k) :
    (∃ text pos, value = .number text pos ∧ text.toInt? = some k) ∨
      ∃ name, value = .path name [] ∧ name.text ≠ "result" ∧ env.lookup name.text = some (.number k) := by
  unfold readTerm at known
  split at known <;> try contradiction
  · exact Or.inl ⟨_, _, rfl, known⟩
  · split at known <;> try contradiction
    rename_i distinct
    split at known <;> try contradiction
    rename_i number lookup
    cases known
    exact Or.inr ⟨_, rfl, by simpa using distinct, lookup⟩

private theorem termBounds_sound {scope : Scope} {env : Env} {value : Value} {b : Bounds}
    (models : Verification.Models scope env) (known : termBounds scope value = some b) :
    ∃ k, readTerm env value = some k ∧ b.lo ≤ k ∧ k ≤ b.hi := by
  unfold termBounds at known
  split at known <;> try contradiction
  · rename_i text pos
    cases digits : text.toInt? <;> simp [digits] at known
    subst b
    rename_i k
    exact ⟨k, by simp [readTerm, digits], Int.le_refl _, Int.le_refl _⟩
  · rename_i name
    split at known <;> try contradiction
    rename_i distinct
    cases found : scope.lookup name.text with
    | none => simp [found] at known
    | some entry =>
      cases entry with
      | none => simp [found] at known
      | some bound =>
        simp [found] at known
        subst bound
        have modeled := models name.text
        rw [found] at modeled
        obtain ⟨r, read, within⟩ := modeled
        cases r <;> simp [Bounds.contains] at within
        exact ⟨_, by simp [readTerm, distinct, read], within⟩

theorem Offset.bounds_sound {scope : Scope} {env : Env} {offset : Offset} {b : Bounds}
    (models : Verification.Models scope env) (known : offset.bounds scope = some b) :
    ∃ shift, offset.read env = some shift ∧ b.lo ≤ shift ∧ shift ≤ b.hi := by
  cases offset with
  | none =>
    cases known
    exact ⟨0, rfl, Int.le_refl _, Int.le_refl _⟩
  | term sub op value =>
    cases found : termBounds scope value <;> simp [Offset.bounds, found] at known
    rename_i bound
    obtain ⟨k, read, lo, hi⟩ := termBounds_sound models found
    subst b
    cases sub
    · exact ⟨k, by simp [Offset.read, read], lo, hi⟩
    · exact ⟨-k, by simp [Offset.read, read], by simp; omega, by simp; omega⟩

/-- Forget the size of a gap only after it establishes an ordinary order. -/
def comparisonFromBounds (cmp : Comparison) (bounds : Bounds) : Option Comparison :=
  match cmp with
  | .le => if bounds.hi < 0 then some .lt else if bounds.hi == 0 then some .le else none
  | .lt => if bounds.hi ≤ 0 then some .lt else if bounds.hi == 1 then some .le else none
  | .ge => if bounds.lo > 0 then some .gt else if bounds.lo == 0 then some .ge else none
  | .gt => if bounds.lo ≥ 0 then some .gt else if bounds.lo == -1 then some .ge else none
  | .eq => if bounds.hi < 0 then some .lt else if bounds.lo > 0 then some .gt
    else if bounds.lo == 0 && bounds.hi == 0 then some .eq else none
  | .ne => if bounds.lo == 0 && bounds.hi == 0 then some .ne else none

theorem comparisonFromBounds_sound {cmp order : Comparison} {b : Bounds} {shift x y : Int}
    (kept : comparisonFromBounds cmp b = some order) (lower : b.lo ≤ shift) (upper : shift ≤ b.hi)
    (proved : RelationalGuards.compare cmp x (y + shift) = true) :
    RelationalGuards.compare order x y = true := by
  cases cmp <;> simp only [comparisonFromBounds] at kept <;>
    repeat' split at kept <;> try contradiction
  all_goals
    cases kept <;> simp_all [RelationalGuards.compare, beq_iff_eq, Bool.and_eq_true] <;> omega

/-- Retain the weakest endpoint that follows from a shifted guarantee. -/
def exportOrder (cmp : Comparison) (bounds : Bounds) : Option (Comparison × Int) :=
  match cmp with
  | .le | .lt => some (cmp, bounds.hi)
  | .ge | .gt => some (cmp, bounds.lo)
  | .eq =>
    if bounds.lo == bounds.hi then some (.eq, bounds.lo)
    else (comparisonFromBounds cmp bounds).map fun order => (order, 0)
  | .ne => (comparisonFromBounds cmp bounds).map fun order => (order, 0)

theorem exportOrder_sound {cmp order : Comparison} {b : Bounds} {shift bound x y : Int}
    (kept : exportOrder cmp b = some (order, bound)) (lower : b.lo ≤ shift) (upper : shift ≤ b.hi)
    (proved : RelationalGuards.compare cmp x (y + shift) = true) :
    RelationalGuards.compare order x (y + bound) = true := by
  cases cmp <;> simp only [exportOrder] at kept
  case eq =>
    split at kept
    · rename_i single
      cases kept
      simp only [beq_iff_eq] at single
      simp [RelationalGuards.compare] at proved ⊢
      omega
    · cases found : comparisonFromBounds .eq b <;> simp [found] at kept
      obtain ⟨rfl, rfl⟩ := kept
      simpa using comparisonFromBounds_sound found lower upper proved
  case ne =>
    cases found : comparisonFromBounds .ne b <;> simp [found] at kept
    obtain ⟨rfl, rfl⟩ := kept
    simpa using comparisonFromBounds_sound found lower upper proved
  all_goals
    cases kept <;> simp [RelationalGuards.compare] at proved ⊢ <;> omega

end Buttermilk.Verification.RelationalOffsets
