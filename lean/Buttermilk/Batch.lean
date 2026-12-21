import Buttermilk.Collect

namespace Buttermilk.Batch
open IR Symbolic

structure Shape where
  empty : String
  full : String
  field : String

def filled (t : Shape) (xs : Result) := Result.tag t.full [(t.field, xs)]

def pack (t : Shape) (xs : List Result) :=
  if xs.isEmpty then Result.tag t.empty [] else filled t (.list xs)

structure Row where
  input : Result
  output : List Result

variable (p : Program) (t : Shape)

/-- A group contributes exactly the suffix returned by its helper, for every prefix.
A leaf contributes zero or one item under the declared predicate. -/
def Fits (env actual : Env) (rules : List Collect.Rule) (row : Row) :=
  ∃ r ∈ rules, ∀ a : List Result, ∃ σ : Sub,
    instEnv σ env = actual ∧ inst σ r.row = row.input ∧
    σ "#acc" = .list a ∧ σ "#out" = .list (a ++ row.output) ∧
    (if r.emit = some (.text "#group") then
      σ "$before" = pack t a ∧ σ "$after" = pack t (a ++ row.output)
    else row.output = (r.emit.map (inst σ)).toList) ∧ Premise p { given := r.given } σ

def Iter (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr) (r : Collect.Rule) :=
  ∀ (σ : Sub) (a suffix : List Result), σ "#acc" = .list a →
    σ "#out" = .list (a ++ suffix) →
    (if r.emit = some (.text "#group") then
      σ "$before" = pack t a ∧ σ "$after" = pack t (a ++ suffix)
    else suffix = (r.emit.map (inst σ)).toList) →
    Premise p { given := r.given } σ →
    EvalBodyIR p ((acc, pack t a) :: (item, inst σ r.row) :: instEnv σ env)
      steps ret (pack t (a ++ suffix))

def verifyStep (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (r : Collect.Rule) : Except String { _u : Unit // Iter p t env item acc steps ret r } := do
  let scope := fun v => (acc, v) :: (item, r.row) :: env
  let c : Context := { given := r.given }
  if group : r.emit = some (.text "#group") then
    let v ← body p c 256 (scope (.text "$before")) steps ret
    if ok : v.val.1 = [] ∧ v.val.2 = .text "$after" then
      return ⟨(), fun σ a xs _ _ eq h => by
        simp only [group, ↓reduceIte] at eq
        have ev := (v.property σ h).2 ok.1
        rw [ok.2] at ev
        rw [← eq.1, ← eq.2]
        exact ev⟩
    throw "expected group helper result"
  else
    match he : r.emit with
    | none =>
      let z ← body p c 256 (scope (.tag t.empty [])) steps ret
      let f ← body p c 256 (scope (filled t (.text "#acc"))) steps ret
      if ok : z.val = ([], .tag t.empty []) ∧ f.val = ([], filled t (.text "#acc")) then
        return ⟨(), fun σ a xs ha _ eq h => by
          simp [he] at eq
          subst xs
          rw [List.append_nil]
          cases a with
          | nil =>
            have ev := (z.property σ h).2 (by rw [ok.1])
            rw [ok.1] at ev
            exact ev
          | cons x xs =>
            have ev := (f.property σ h).2 (by rw [ok.2])
            rw [ok.2] at ev
            simpa [scope, instEnv, inst, filled, ha, pack] using ev⟩
      throw "expected unchanged batch"
    | some x =>
      let z ← body p c 256 (scope (.tag t.empty [])) steps ret
      let f ← body p (Collect.context r) 256 (scope (filled t (.text "#acc"))) steps ret
      if ok : z.val = ([], filled t (.list [x])) ∧ f.val = ([], filled t (.text "#out")) then
        return ⟨(), fun σ a xs ha hz eq h => by
          simp only [group, ↓reduceIte] at eq
          rw [he] at eq
          change xs = [inst σ x] at eq
          subst xs
          cases a with
          | nil =>
            have ev := (z.property σ h).2 (by rw [ok.1])
            rw [ok.1] at ev
            exact ev
          | cons y ys =>
            have pre : Premise p (Collect.context r) σ := by
              refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
              simp [Collect.context, he, inst, ha, hz, appendItem]
            have ev := (f.property σ pre).2 (by rw [ok.2])
            rw [ok.2] at ev
            simpa [scope, instEnv, inst, filled, ha, hz, pack] using ev⟩
      throw "expected singleton and ordered extension"

def check (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr) :
    (rules : List Collect.Rule) → Except String { _u : Unit // ∀ r ∈ rules, Iter p t env item acc steps ret r }
  | [] => pure ⟨(), by simp⟩
  | r :: rs => do
    let head ← verifyStep p t env item acc steps ret r
    let tail ← check env item acc steps ret rs
    return ⟨(), by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x; exact head.property
      · exact tail.property x h⟩

theorem fold (env actual : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (rules : List Collect.Rule) (step : ∀ r ∈ rules, Iter p t env item acc steps ret r)
    (rows : List Row) (valid : ∀ r ∈ rows, Fits p t env actual rules r) (a : List Result) :
    EvalFoldIR p actual item acc steps ret (.items (rows.map Row.input)) (pack t a)
      (pack t (a ++ rows.flatMap Row.output)) := by
  induction rows generalizing a with
  | nil => simp only [List.flatMap_nil, List.append_nil]; exact .done rfl
  | cons row rows ih =>
    obtain ⟨r, hr, fits⟩ := valid row (by simp)
    obtain ⟨σ, he, hi, ha, hz, ho, hg⟩ := fits a
    have ev := step r hr σ a row.output ha hz ho hg
    rw [he, hi] at ev
    rw [List.flatMap_cons, ← List.append_assoc]
    exact .next rfl ev (ih (fun x hx => valid x (by simp [hx])) _)

def Collects (params : List (String × String)) (steps : List IR.Step) (out : Expr)
    (args : List Result) (src seed : Result) (rules : List Collect.Rule) (l s : String) :=
  let base := bindNames params args
  let env := (s, seed) :: (l, src) :: base
  ∀ σ (rows : List Row) (a : List Result), inst σ src = .list (rows.map Row.input) → inst σ seed = pack t a →
    (∀ r ∈ rows, Fits p t env (instEnv σ env) rules r) →
    EvalBodyIR p (instEnv σ base) steps out (pack t (a ++ rows.flatMap Row.output))

def certify (params : List (String × String)) (args : List Result) (src seed : Result)
    (rules : List Collect.Rule) : (steps : List IR.Step) → (out : Expr) →
    Except String { _u : Unit // ∃ l s, Collects p t params steps out args src seed rules l s }
  | [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc start steps ret], .ref kind name _ => do
    if ok : kind ≠ .value ∧ name = result then
      let base := bindNames params args
      let env := (s, seed) :: (l, src) :: base
      let coll ← Membership.confirm p base source src
      let zero ← Membership.confirm p ((l, src) :: base) initial seed
      let input ← Membership.confirm p env collection src
      let init ← Membership.confirm p env start seed
      let all ← check p t env item acc steps ret rules
      return ⟨(), l, s, fun σ rows a hx ha valid => by
        have x := input.property σ
        have z := init.property σ
        rw [hx] at x
        rw [ha] at z
        have loop := fold p t env _ item acc steps ret rules all.property rows valid a
        rw [ok.2]
        exact .bind (coll.property σ) (.bind (zero.property σ)
          (.fold x rfl z loop (.ret (.scoped ok.1 (by simp)))))⟩
    throw "expected fold result"
  | _, _ => throw "expected one list fold"
end Buttermilk.Batch
