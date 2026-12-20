import Std

namespace Buttermilk

/-- A state may have several actions with the same destination or none. -/
structure TransitionSystem (State Action : Type) where
  initial : List State
  next : State → List (Action × State)

namespace TransitionSystem

variable {S A : Type} (m : TransitionSystem S A)

inductive Within : Nat → S → Prop
  | start (h : s ∈ m.initial) : Within 0 s
  | stay (h : Within n s) : Within (n + 1) s
  | move (h : Within n s) (edge : (a, t) ∈ m.next s) : Within (n + 1) t

def Reachable (s : S) := ∃ n, m.Within n s

variable [DecidableEq S]

/-- Keep the first visit to each state, in breadth-first order. -/
def explore : Nat → List S
  | 0 => m.initial.eraseDups
  | n + 1 =>
    let seen := explore n
    (seen ++ seen.flatMap (fun s => (m.next s).map Prod.snd)).eraseDups

/-- A state is listed exactly when a path of at most n actions reaches it. -/
theorem mem_explore (s : S) (n : Nat) : s ∈ m.explore n ↔ m.Within n s := by
  induction n generalizing s with
  | zero =>
    simp only [explore, List.mem_eraseDups]
    exact ⟨.start, fun h => by cases h; assumption⟩
  | succ n ih =>
    simp only [explore, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_map, ih]
    constructor
    · rintro (h | ⟨prev, h, ⟨a, t⟩, edge, eq⟩)
      · exact .stay h
      · change t = s at eq
        subst t
        exact .move h edge
    · intro h
      cases h with
      | stay h => exact .inl h
      | move h edge => exact .inr ⟨_, h, _, edge, rfl⟩

/-- Certify only when no outgoing edge leaves the explored set. -/
def certifies (n : Nat) (safe : S → Bool) : Bool :=
  let seen := m.explore n
  seen.all fun s => safe s && (m.next s).all fun e => decide (e.2 ∈ seen)

/-- A closed exploration proves safety even for paths longer than its bound. -/
theorem certifies_sound (n : Nat) (safe : S → Bool) (ok : m.certifies n safe = true)
    {s : S} (reachable : m.Reachable s) : safe s = true := by
  simp only [certifies, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  suffices s ∈ m.explore n from (ok s this).1
  obtain ⟨_, path⟩ := reachable
  induction path with
  | start h =>
    apply (m.mem_explore _ _).mpr
    clear ok
    induction n with
    | zero => exact .start h
    | succ _ ih => exact .stay ih
  | stay _ ih => exact ih
  | move _ edge ih => exact (ok _ ih).2 _ edge

end TransitionSystem
end Buttermilk
