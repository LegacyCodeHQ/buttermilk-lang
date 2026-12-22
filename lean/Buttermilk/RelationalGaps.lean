import Buttermilk.RelationalGuards

/-! Repeated relaxation of integer gaps between numeric paths. -/
namespace Buttermilk.Verification.RelationalGaps

open RelationalGuards (Path)

structure Edge where
  left : Path
  right : Path
  gap : Int

def Edge.Holds (edge : Edge) (env : Env) : Prop :=
  ∃ x y, edge.left.read env = some (.number x) ∧ edge.right.read env = some (.number y) ∧
    x + edge.gap ≤ y

def fromOrder (edge : RelationalGuards.Edge) : Edge :=
  ⟨edge.left, edge.right, if edge.strict then 1 else 0⟩

theorem fromOrder_sound {edge : RelationalGuards.Edge} {env : Env}
    (modeled : edge.holds env) : (fromOrder edge).Holds env := by
  obtain ⟨x, y, left, right, ordered⟩ := modeled
  refine ⟨x, y, left, right, ?_⟩
  cases strict : edge.strict <;> simp [fromOrder, RelationalGuards.ordered, strict] at * <;> omega

private abbrev Reached := List (Path × Int)

private def offer (seen : Reached) (path : Path) (gap : Int) : Reached :=
  match seen.lookup path with
  | some best => if gap ≤ best then seen else (path, gap) :: seen.filter (·.1 != path)
  | none => (path, gap) :: seen

private def relax (edges : List Edge) (seen : Reached) : Reached :=
  edges.foldl (fun updated edge =>
    match seen.lookup edge.left with
    | some gap => offer updated edge.right (gap + edge.gap)
    | none => updated) seen

private def reach (edges : List Edge) : Nat → Reached → Reached
  | 0, seen => seen
  | n + 1, seen => reach edges n (relax edges seen)

def proves (edges : List Edge) (left right : Path) (gap : Int) : Bool :=
  ((reach edges edges.length [(left, 0)]).lookup right).any (fun found => gap ≤ found)

private def Reached.Models (env : Env) (x : Int) (seen : Reached) : Prop :=
  ∀ path gap, (path, gap) ∈ seen → ∃ y, path.read env = some (.number y) ∧ x + gap ≤ y

private theorem lookup_member {seen : Reached} {path : Path} {gap : Int}
    (found : seen.lookup path = some gap) : (path, gap) ∈ seen := by
  obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp found
  rw [split]
  simp

private theorem offer_sound {env : Env} {x y gap : Int} {seen : Reached} {path : Path}
    (models : Reached.Models env x seen) (read : path.read env = some (.number y)) (bound : x + gap ≤ y) :
    Reached.Models env x (offer seen path gap) := by
  have insert (rest : Reached) (prior : Reached.Models env x rest) :
      Reached.Models env x ((path, gap) :: rest) := by
    intro other distance mem
    rcases List.mem_cons.mp mem with same | tail
    · cases same
      exact ⟨y, read, bound⟩
    · exact prior other distance tail
  unfold offer
  split
  · split
    · exact models
    · exact insert _ (fun p d mem => models p d (List.mem_filter.mp mem).1)
  · exact insert _ models

private theorem relax_sound {env : Env} {x : Int} {edges : List Edge} {seen : Reached}
    (facts : ∀ edge ∈ edges, edge.Holds env) (models : Reached.Models env x seen) :
    Reached.Models env x (relax edges seen) := by
  unfold relax
  have iterate (pending : List Edge) (start : Reached)
      (inEdges : ∀ edge ∈ pending, edge.Holds env) (initial : Reached.Models env x start) :
      Reached.Models env x (pending.foldl (fun updated edge =>
        match seen.lookup edge.left with
        | some gap => offer updated edge.right (gap + edge.gap)
        | none => updated) start) := by
    induction pending generalizing start with
    | nil => exact initial
    | cons edge rest ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun e mem => inEdges e (List.mem_cons_of_mem _ mem))
      split
      · rename_i gap found
        obtain ⟨a, seenLeft, accumulated⟩ := models edge.left gap (lookup_member found)
        obtain ⟨b, c, left, right, link⟩ := inEdges edge (by simp)
        rw [seenLeft] at left
        cases left
        exact offer_sound initial right (by omega)
      · exact initial
  exact iterate edges seen facts models

private theorem reach_sound {env : Env} {x : Int} {edges : List Edge}
    (facts : ∀ edge ∈ edges, edge.Holds env) (fuel : Nat) {seen : Reached}
    (models : Reached.Models env x seen) : Reached.Models env x (reach edges fuel seen) := by
  induction fuel generalizing seen with
  | zero => exact models
  | succ n ih => exact ih (relax_sound facts models)

theorem proves_sound {env : Env} {edges : List Edge} {left right : Path} {x gap : Int}
    (facts : ∀ edge ∈ edges, edge.Holds env)
    (first : left.read env = some (.number x))
    (checked : proves edges left right gap = true) :
    ∃ y, right.read env = some (.number y) ∧ x + gap ≤ y := by
  have initial : Reached.Models env x [(left, 0)] := by
    intro path distance mem
    have same := List.mem_singleton.mp mem
    cases same
    exact ⟨x, first, by omega⟩
  have reached := reach_sound facts edges.length initial
  unfold proves at checked
  cases found : (reach edges edges.length [(left, 0)]).lookup right <;> simp [found] at checked
  obtain ⟨y, read, bound⟩ := reached _ _ (lookup_member found)
  exact ⟨y, read, by omega⟩

/-- A gap query normally gets its left endpoint from an edge. This avoids
assuming an unbound path itself supplies a numeric value. -/
def witnessed (edges : List Edge) (left right : Path) (gap : Int) : Bool :=
  (edges.any fun e => e.left == left || e.right == left) && proves edges left right gap

theorem witnessed_sound {env : Env} {edges : List Edge} {left right : Path} {gap : Int}
    (facts : ∀ edge ∈ edges, edge.Holds env) (checked : witnessed edges left right gap = true) :
    ∃ x y, left.read env = some (.number x) ∧ right.read env = some (.number y) ∧ x + gap ≤ y := by
  simp only [witnessed, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨edge, mem, eq⟩, found⟩ := checked
  obtain ⟨a, b, first, second, _⟩ := facts edge mem
  have read : ∃ x, left.read env = some (.number x) := by
    rcases eq with eq | eq
    · exact ⟨a, eq ▸ first⟩
    · exact ⟨b, eq ▸ second⟩
  obtain ⟨x, read⟩ := read
  obtain ⟨y, finish, gap⟩ := proves_sound facts read found
  exact ⟨x, y, read, finish, gap⟩

end Buttermilk.Verification.RelationalGaps
