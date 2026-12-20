import Buttermilk.TransitionSystem

namespace Buttermilk

variable {S A : Type} [DecidableEq S] [DecidableEq A]
  (next : S → List (A × S)) (start : S)

inductive Route : S → List A → S → Prop
  | nil : Route s [] s
  | step : (a, t) ∈ next s → Route t tail u → Route s (a :: tail) u

def follows (dest : S) : S → List A → Bool
  | s, [] => decide (s = dest)
  | s, a :: tail => (next s).any fun e => decide (e.1 = a) && follows dest e.2 tail

theorem follows_iff (s dest : S) (path : List A) :
    follows next dest s path = true ↔ Route next s path dest := by
  induction path generalizing s with
  | nil =>
    simp only [follows, decide_eq_true_eq]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons a tail ih =>
    simp only [follows, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨b, t⟩, edge, eq, rest⟩
      change b = a at eq
      subst b
      exact .step edge rest
    · intro h
      cases h with
      | step edge rest => exact ⟨_, edge, rfl, rest⟩

def certifyRoutes (n : Nat) (rows : List (S × List A)) : Bool :=
  decide ((start, []) ∈ rows) && rows.all fun row =>
    follows next row.1 start row.2 && decide (row.2.length ≤ n) &&
      (decide (row.2.length = n) || (next row.1).all fun e =>
        rows.any fun other => decide (other.1 = e.2) &&
          decide (other.2.length ≤ row.2.length + 1))

variable {n : Nat} {rows : List (S × List A)}

theorem certified_valid (ok : certifyRoutes next start n rows = true) {s : S} {path : List A}
    (listed : (s, path) ∈ rows) : Route next start path s ∧ path.length ≤ n := by
  simp only [certifyRoutes, Bool.and_eq_true, List.all_eq_true, follows_iff,
    decide_eq_true_eq] at ok
  exact (ok.2 _ listed).1

theorem certified_complete (ok : certifyRoutes next start n rows = true) {s : S} {k : Nat}
    (reachable : (TransitionSystem.mk [start] next).Within k s) (bound : k ≤ n) :
    ∃ path, (s, path) ∈ rows ∧ path.length ≤ k := by
  simp only [certifyRoutes, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq] at ok
  induction reachable with
  | start h =>
    simp at h
    subst h
    exact ⟨[], ok.1, Nat.le_refl _⟩
  | stay _ ih =>
    obtain ⟨path, mem, short⟩ := ih (by omega)
    exact ⟨path, mem, by omega⟩
  | move _ edge ih =>
    obtain ⟨path, mem, short⟩ := ih (by omega)
    have more := (ok.2 _ mem).2
    simp only at more
    obtain ⟨⟨dest, route⟩, listed, eq, length⟩ := more.resolve_left (by omega) _ edge
    simp only at eq length
    subst dest
    exact ⟨route, listed, by omega⟩

end Buttermilk
