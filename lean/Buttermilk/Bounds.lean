import Buttermilk.Eval

/-! Bounds for function contracts (notebook: reference/verification).
A local with unknown value still hides a global of the same name. -/

namespace Buttermilk.Verification

/-- The integer values admitted by a clause. -/
def Holds (c : Predicate) (x : Int) : Prop :=
  match c.comparison with
  | .gt => x > c.literal.toInt!
  | .ge => x ≥ c.literal.toInt!

/-- The least integer satisfying this clause. -/
def lower (c : Predicate) : Int :=
  c.literal.toInt! + if c.comparison == .gt then 1 else 0

theorem holds_iff (c : Predicate) (x : Int) : Holds c x ↔ lower c ≤ x := by
  cases h : c.comparison <;> simp [Holds, lower, h] <;> omega

def describe (c : Predicate) : String :=
  let op := if c.comparison == .gt then ">" else ">="
  s!"{c.subject.text} {op} {c.literal}"

structure Bounds where
  lo : Int
  hi : Int
  deriving Repr

def Bounds.contains (b : Bounds) (r : Result) : Prop :=
  ∃ x, r = .number x ∧ b.lo ≤ x ∧ x ≤ b.hi

/-- The domain is the intersection of the requirement and the signed int range. -/
def input (pre : Option Predicate) : Bounds :=
  ⟨match pre with | none => intMin | some c => max intMin (lower c), intMax⟩

/-- No precondition means every representable integer is admitted. -/
def Admitted (pre : Option Predicate) (x : Int) : Prop :=
  intMin ≤ x ∧ x ≤ intMax ∧ ∀ c, pre = some c → Holds c x

theorem input_contains {pre : Option Predicate} {x : Int} (h : Admitted pre x) :
    (input pre).contains (.number x) := by
  cases pre <;> simp [Admitted, Bounds.contains, input, holds_iff] at h ⊢ <;> omega

abbrev Scope := List (String × Option Bounds)
abbrev Env := List (String × Result)

/-- Known names have the stated bounds. An absent name is absent at runtime too. -/
def Models (s : Scope) (env : Env) : Prop :=
  ∀ n, match s.lookup n with
    | none => env.lookup n = none
    | some none => True
    | some (some b) => ∃ r, env.lookup n = some r ∧ b.contains r

theorem empty_models : Models [] [] := by intro n; simp

theorem Models.bind {s : Scope} {env : Env} (h : Models s env) (n : String)
    {r : Result} {b : Option Bounds} (hb : ∀ i, b = some i → i.contains r) :
    Models ((n, b) :: s) ((n, r) :: env) := by
  intro k
  by_cases hk : k = n
  · subst k
    cases b <;> simp_all
  · have hne : (k == n) = false := by simpa using hk
    simpa only [List.lookup_cons, hne] using h k

/-- Resolve only literals and aliases. Each jump to a global consumes one
declaration of fuel and drops local bindings. Acyclic aliases need no more. -/
def atom (file : File) (s : Scope) : Nat → Value → String → Option Bounds
  | _, .number text _, _ => some ⟨text.toInt!, text.toInt!⟩
  | fuel, .path n [], ty =>
    if (choiceOf? file ty n.text).isSome then none else
    match s.lookup n.text with
    | some b => b
    | none =>
      match fuel, file.values.find? (·.name.text == n.text) with
      | k + 1, some v => atom file [] k v.value v.type.text
      | _, _ => none
  | _, _, _ => none
termination_by fuel _ _ => fuel

/-- Every evaluation of an accepted literal or alias is in the inferred bounds. -/
theorem atom_sound {file : File} {s : Scope} {env : Env} {v : Value} {ty : String}
    {r : Result} {b : Bounds} (hs : Models s env) (fuel : Nat)
    (ha : atom file s fuel v ty = some b) (he : Evaluates file env v ty r) :
    b.contains r := by
  induction fuel using Nat.strongRecOn generalizing s env v ty r with
  | ind fuel ih =>
    cases he <;> try (simp only [atom] at ha; contradiction)
    case number =>
      simp only [atom, Option.some.injEq] at ha
      subst b
      simp [Bounds.contains]
    case tagAlone h => rw [atom.eq_def] at ha; simp [h] at ha
    case param head parts a hl hn hp =>
      cases parts with
      | cons => simp [atom] at ha
      | nil =>
        rw [atom.eq_def] at ha
        simp only [hn rfl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha
        have hm := hs head.text
        cases h : s.lookup head.text with
        | none => simp [h, hl] at hm
        | some i =>
          simp [h] at ha
          subst i
          simp [h, hl] at hm
          simp [Result.project] at hp
          exact hp ▸ hm
    case value head parts d a hd hv hl hn hp =>
      cases parts with
      | cons => simp [atom] at ha
      | nil =>
        simp [Result.project] at hp
        subst r
        have hm := hs head.text
        cases h : s.lookup head.text with
        | some i =>
          rw [atom.eq_def] at ha
          cases i <;> simp [h, hl, hn rfl] at hm ha
        | none =>
          cases fuel with
          | zero => simp [atom, h] at ha
          | succ k =>
            simp [atom, h, hd, hn rfl] at ha
            exact ih k (by omega) empty_models ha hv

end Buttermilk.Verification
