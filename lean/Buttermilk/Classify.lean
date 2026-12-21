import Buttermilk.Membership

namespace Buttermilk.Classify
open IR Symbolic

structure Tags where
  empty : String
  ordinary : String
  hit : String

inductive State where
  | empty | ordinary | hit

def tag (t : Tags) (s : State) : Result :=
  .tag (match s with | .empty => t.empty | .ordinary => t.ordinary | .hit => t.hit) []

def advance (s : State) (marked : Bool) : State :=
  if marked then .hit else match s with
  | .hit => .hit
  | _ => .ordinary

structure Row where
  value : Result
  marked : Bool

/-- An empty suffix keeps the incoming state. Any mark wins, including
one already seen before the suffix. -/
def classify (rows : List Row) (initial : State) : State :=
  if rows.isEmpty then initial else advance initial (rows.any Row.marked)

theorem empty_iff (rows : List Row) : classify rows .empty = .empty ↔ rows = [] := by
  cases rows with
  | nil => simp [classify]
  | cons r rs =>
    simp only [classify, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases (r :: rs).any Row.marked <;> simp [advance]

theorem hit_iff (rows : List Row) :
    classify rows .empty = .hit ↔ ∃ r ∈ rows, r.marked = true := by
  rw [← List.any_eq_true]
  cases rows with
  | nil => simp [classify]
  | cons r rs =>
    simp only [classify, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases (r :: rs).any Row.marked <;> simp [advance]

theorem classify_cons (r : Row) (rs : List Row) (s : State) :
    classify (r :: rs) s = classify rs (advance s r.marked) := by
  cases rs with
  | nil => simp [classify]
  | cons x xs =>
    simp only [classify, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.any_cons]
    cases s <;> cases r.marked <;> simp [advance]

variable (p : Program) (t : Tags)

def StepOK (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr) (r : Row) (s : State) :=
  ∀ σ, EvalBodyIR p ((acc, tag t s) :: (item, inst σ r.value) :: instEnv σ env)
    ss ret (tag t (advance s r.marked))

def checkStep (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr) (r : Row) (s : State) :
    Except String { _u : Unit // StepOK p t env item acc ss ret r s } := do
  let v ← body p {} 256 ((acc, tag t s) :: (item, r.value) :: env) ss ret
  if ok : v.val.1 = [] ∧ v.val.2 = tag t (advance s r.marked) then
    return ⟨(), fun σ => by
      have ev := (v.property σ (by simp [Premise])).2 ok.1
      rw [ok.2] at ev
      simpa [instEnv, tag, inst] using ev⟩
  throw "unexpected classification transition"

def check (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr) :
    (rules : List Row) → Except String { _u : Unit // ∀ r ∈ rules, ∀ s, StepOK p t env item acc ss ret r s }
  | [] => pure ⟨(), by simp⟩
  | r :: rs => do
    let first ← checkStep p t env item acc ss ret r .empty
    let next ← checkStep p t env item acc ss ret r .ordinary
    let hit ← checkStep p t env item acc ss ret r .hit
    let rest ← check env item acc ss ret rs
    return ⟨(), by
      intro rule hr s
      rcases List.mem_cons.mp hr with h | h
      · subst rule
        cases s
        · exact first.property
        · exact next.property
        · exact hit.property
      · exact rest.property rule h s⟩

/-- Each input instantiates a checked row pattern while leaving the
function's outer environment unchanged. Payloads may vary between rows. -/
def Fits (env actual : Env) (rules : List Row) (row : Row) :=
  ∃ r ∈ rules, ∃ σ : Sub, instEnv σ env = actual ∧ inst σ r.value = row.value ∧ r.marked = row.marked

theorem fold (env actual : Env) (item acc : String) (ss : List IR.Step) (ret : Expr)
    (rules : List Row) (all : ∀ r ∈ rules, ∀ s, StepOK p t env item acc ss ret r s)
    (rows : List Row) (valid : ∀ r ∈ rows, Fits env actual rules r) (s : State) :
    EvalFoldIR p actual item acc ss ret (.items (rows.map Row.value)) (tag t s)
      (tag t (classify rows s)) := by
  induction rows generalizing s with
  | nil => exact .done rfl
  | cons r rs ih =>
    obtain ⟨rule, hr, σ, he, hv, hm⟩ := valid r (by simp)
    have ev := all rule hr s σ
    rw [he, hv, hm] at ev
    rw [classify_cons]
    exact .next rfl ev (ih (fun x hx => valid x (by simp [hx])) _)

def Classifies (params : List (String × String)) (steps : List IR.Step) (out : Expr)
    (rules : List Row) (l s : String) :=
  let src := Result.text "#items"
  let base := bindNames params [src]
  let env := (s, tag t .empty) :: (l, src) :: base
  ∀ σ (rows : List Row), σ "#items" = .list (rows.map Row.value) →
    (∀ r ∈ rows, Fits env (instEnv σ env) rules r) →
    EvalBodyIR p (instEnv σ base) steps out (tag t (classify rows .empty))

def certify (params : List (String × String)) (rules : List Row) :
    (steps : List IR.Step) → (out : Expr) →
    Except String { _u : Unit // ∃ l s, Classifies p t params steps out rules l s }
  | [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc start steps ret], .ref kind name _ => do
    if ok : kind ≠ .value ∧ name = result then
      let src := Result.text "#items"
      let base := bindNames params [src]
      let seed := tag t .empty
      let env := (s, seed) :: (l, src) :: base
      let coll ← Membership.confirm p base source src
      let zero ← Membership.confirm p ((l, src) :: base) initial seed
      let input ← Membership.confirm p env collection src
      let init ← Membership.confirm p env start seed
      let all ← check p t env item acc steps ret rules
      return ⟨(), l, s, fun σ rows hx valid => by
        have x := input.property σ
        have z := init.property σ
        have hsrc : inst σ src = .list (rows.map Row.value) := hx
        have hseed : inst σ seed = tag t .empty := rfl
        rw [hsrc] at x
        rw [hseed] at z
        have loop := fold p t env _ item acc steps ret rules all.property rows valid .empty
        rw [ok.2]
        exact .bind (coll.property σ) (.bind (zero.property σ)
          (.fold x rfl z loop (.ret (.scoped ok.1 (by simp)))))⟩
    throw "expected classification result"
  | _, _ => throw "expected one classification fold"
end Buttermilk.Classify
