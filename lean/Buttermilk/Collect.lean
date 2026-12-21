import Buttermilk.Membership

namespace Buttermilk.Collect
open IR Symbolic

structure Rule where
  row : Result
  emit : Option Result
  given : List ((String × List Result) × Result)

def context (r : Rule) : Context :=
  { given := r.given, append := r.emit.map fun x => (.text "#acc", x, .text "#out") }

structure Row where
  input : Result
  output : Option Result

variable (p : Program)

/-- Each row has a case with the same function inputs, for any accumulated prefix. -/
def Fits (env : Env) (actual : Env) (rules : List Rule) (row : Row) :=
  ∃ r ∈ rules, ∀ a : List Result, ∃ σ : Sub,
    instEnv σ env = actual ∧ inst σ r.row = row.input ∧
    r.emit.map (inst σ) = row.output ∧ σ "#acc" = .list a ∧
    σ "#out" = .list (a ++ row.output.toList) ∧ Premise p { given := r.given } σ

def Iter (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr) (r : Rule) :=
  ∀ σ, Premise p (context r) σ →
    EvalBodyIR p ((acc, σ "#acc") :: (item, inst σ r.row) :: instEnv σ env)
      steps ret (if r.emit.isSome then σ "#out" else σ "#acc")

def check (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr) :
    (rules : List Rule) → Except String { _u : Unit // ∀ r ∈ rules, Iter p env item acc steps ret r }
  | [] => pure ⟨(), by simp⟩
  | r :: rs => do
    let v ← body p (context r) 256 ((acc, .text "#acc") :: (item, r.row) :: env) steps ret
    if ok : v.val.1 = [] ∧ v.val.2 = .text (if r.emit.isSome then "#out" else "#acc") then
      let rest ← check env item acc steps ret rs
      return ⟨(), by
        intro rule hr
        rcases List.mem_cons.mp hr with h | h
        · subst rule
          intro σ pre
          have ev := (v.property σ pre).2 ok.1
          rw [ok.2] at ev
          split <;> rename_i e <;> simp [e] at ev <;> exact ev
        · exact rest.property _ h⟩
    throw "wrong row contribution"

theorem fold (env actual : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (rules : List Rule) (step : ∀ r ∈ rules, Iter p env item acc steps ret r)
    (rows : List Row) (valid : ∀ r ∈ rows, Fits p env actual rules r) (a : List Result) :
    EvalFoldIR p actual item acc steps ret (.items (rows.map Row.input)) (.list a)
      (.list (a ++ rows.flatMap fun r => r.output.toList)) := by
  induction rows generalizing a with
  | nil => simp only [List.flatMap_nil, List.append_nil]; exact .done rfl
  | cons row rows ih =>
    obtain ⟨r, hr, fits⟩ := valid row (by simp)
    obtain ⟨σ, he, hi, ho, ha, hz, hg⟩ := fits a
    subst actual
    have pre : Premise p (context r) σ := by
      refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, ?_⟩
      rw [← ho] at hz
      cases h : r.emit <;> simp [context, h, inst, ha, hz, appendItem]
    have ev := step r hr σ pre
    rw [ha, hi, hz, ← ho] at ev
    rw [List.flatMap_cons, ← List.append_assoc, ← ho]
    refine .next rfl ?_ (ih (fun x hx => valid x (by simp [hx])) _)
    cases h : r.emit <;> simp [h] at ev ⊢ <;> exact ev

def Collects (params : List (String × String)) (steps : List IR.Step) (out : Expr)
    (args : List Result) (src seed : Result) (rules : List Rule) (l s : String) :=
  let base := bindNames params args
  let env := (s, seed) :: (l, src) :: base
  ∀ σ (rows : List Row) (a : List Result), inst σ src = .list (rows.map Row.input) → inst σ seed = .list a →
    (∀ r ∈ rows, Fits p env (instEnv σ env) rules r) →
    EvalBodyIR p (instEnv σ base) steps out (.list (a ++ rows.flatMap fun r => r.output.toList))

def certify (params : List (String × String)) (args : List Result) (src seed : Result)
    (rules : List Rule) : (steps : List IR.Step) → (out : Expr) →
    Except String { _u : Unit // ∃ l s, Collects p params steps out args src seed rules l s }
  | [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc start steps ret], .ref kind name _ => do
    if ok : kind ≠ .value ∧ name = result then
      let base := bindNames params args
      let env := (s, seed) :: (l, src) :: base
      let coll ← Membership.confirm p base source src
      let zero ← Membership.confirm p ((l, src) :: base) initial seed
      let input ← Membership.confirm p env collection src
      let init ← Membership.confirm p env start seed
      let all ← check p env item acc steps ret rules
      return ⟨(), l, s, fun σ rows a hx ha valid => by
        have x := input.property σ
        have z := init.property σ
        rw [hx] at x
        rw [ha] at z
        have loop := fold p env _ item acc steps ret rules all.property rows valid a
        rw [ok.2]
        exact .bind (coll.property σ) (.bind (zero.property σ)
          (.fold x rfl z loop (.ret (.scoped ok.1 (by simp)))))⟩
    throw "expected fold result"
  | _, _ => throw "expected one list fold"
end Buttermilk.Collect
