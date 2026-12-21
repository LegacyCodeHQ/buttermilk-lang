import Buttermilk.Membership

namespace Buttermilk.LastLookup
open IR Symbolic
open Buttermilk.Membership (tag confirm)

structure Row where
  key : String
  value : Result
  children : Membership.Rows

def slot (xs : Result) (q k : String) (acc answer : Result) (σ : Sub) : Sub :=
  fun name => if name = "#items" then xs else if name = "#needle" then .text q
    else if name = "#child" then .text k else if name = "#acc" then acc
    else if name = "#answer" then answer else σ name

def Fits (outer inner : Result) (row : Row) : Prop :=
  (∀ e ∈ row.children, Membership.Fits inner e) ∧
  ∃ σ : Sub, σ "$key" = .text row.key ∧ σ "$children" = .list (row.children.map Prod.snd) ∧
    ∀ xs q k acc answer, inst (slot xs q k acc answer σ) outer = row.value

def scope (xs q k l s miss : String) : Env :=
  [(s, tag miss), (l, .text "#items"), (xs, .text "#items"),
   (q, .text "#needle"), (k, .text "#child")]

def context (helper : String) (b : Bool) : Context :=
  { comparison := some b
    given := [((helper, [.text "$children", .text "#child"]), .text "#answer")] }

variable (p : Program)

def Iter (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr)
    (outer : Result) (helper : String) (b : Bool) :=
  ∀ σ, Premise p (context helper b) σ →
    EvalBodyIR p ((acc, σ "#acc") :: (item, inst σ outer) :: instEnv σ env)
      ss ret (if b then σ "#answer" else σ "#acc")

def checkIter (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr)
    (outer : Result) (helper : String) (b : Bool) :
    Except String { _u : Unit // Iter p env item acc ss ret outer helper b } := do
  let v ← body p (context helper b) 256 ((acc, .text "#acc") :: (item, outer) :: env) ss ret
  if ok : v.val.1 = [] ∧ v.val.2 = (if b then .text "#answer" else .text "#acc") then
    return ⟨(), fun σ h => by
      have ev := (v.property σ h).2 ok.1
      rw [ok.2] at ev
      cases b <;> exact ev⟩
  throw "expected child membership on a match and the previous result otherwise"

def answer (hit miss key : String) (r : Row) :=
  if key ∈ r.children.map Prod.fst then tag hit else tag miss

def update (hit miss query key : String) (prior : Result) (r : Row) :=
  if r.key == query then answer hit miss key r else prior

/-- The final match wins, even if an earlier matching row contained the child. -/
theorem lastMatch (hit miss query key : String) (rows : List Row) :
    rows.foldl (update hit miss query key) (tag miss) =
      ((rows.reverse.find? (·.key == query)).map (answer hit miss key)).getD (tag miss) := by
  conv => lhs; rw [← List.reverse_reverse rows]
  generalize rows.reverse = rev
  induction rev with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.key == query <;> simp [List.foldl_append, ih, update, h]

theorem fold (xs q k l s miss hit item acc helper : String) (ss : List IR.Step)
    (ret : Expr) (outer inner : Result)
    (step : ∀ b, Iter p (scope xs q k l s miss) item acc ss ret outer helper b)
    (f : IR.Function) (hf : p.functions.find? (·.name == helper) = some f)
    (search : Membership.Searches p f.params f.steps f.returnValue inner hit miss)
    (allRows : Result) (query key : String) (rows : List Row)
    (valid : ∀ r ∈ rows, Fits outer inner r) (state : Result) :
    EvalFoldIR p [(s, tag miss), (l, allRows), (xs, allRows), (q, .text query), (k, .text key)]
      item acc ss ret (.items (rows.map Row.value)) state
      (rows.foldl (update hit miss query key) state) := by
  induction rows generalizing state with
  | nil => exact .done rfl
  | cons r rest ih =>
    obtain ⟨children, σ, hk, hc, shape⟩ := valid r (by simp)
    let sub := slot allRows query key state (answer hit miss key r) σ
    have pre : Premise p (context helper (r.key == query)) sub := by
      refine ⟨?_, ?_, by simp [context]⟩
      · intro g args v h hg
        simp only [context, List.lookup_cons] at h
        split at h <;> simp_all only [List.lookup_nil, reduceCtorEq, Option.some.injEq]
        rename_i heq
        have pair := eq_of_beq heq
        obtain ⟨eq, rfl⟩ := Prod.mk.inj pair
        subst v
        rw [eq] at hg
        have same := Option.some.inj (hg.symm.trans hf)
        subst g
        simpa [inst, sub, slot, hc, answer] using search r.children key children
      · simp [context, Op.test, sub, slot, hk]
    have ev := step _ sub pre
    rw [shape] at ev
    simp only [scope, sub, instEnv, inst, slot, tag] at ev
    exact .next rfl ev (ih (fun e m => valid e (by simp [m])) _)

def Searches (params : List (String × String)) (steps : List IR.Step) (out : Expr)
    (outer inner : Result) (hit miss : String) :=
  ∀ (rows : List Row) (query key : String), (∀ r ∈ rows, Fits outer inner r) →
    EvalBodyIR p (bindNames params [.list (rows.map Row.value), .text query, .text key]) steps out
      (rows.foldl (update hit miss query key) (tag miss))

def checkFold (helper : String) (outer inner : Result) (hit miss : String)
    (f : IR.Function) (hf : p.functions.find? (·.name == helper) = some f)
    (search : Membership.Searches p f.params f.steps f.returnValue inner hit miss) :
    (params : List (String × String)) → (steps : List IR.Step) → (out : Expr) →
    Except String { _u : Unit // Searches p params steps out outer inner hit miss }
  | [(xs, _), (q, _), (k, _)], [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc seed ss ret], out => do
    let items := Result.text "#items"
    let params := [(xs, items), (q, Result.text "#needle"), (k, Result.text "#child")]
    let env := scope xs q k l s miss
    let coll ← confirm p params source items
    let base ← confirm p ((l, items) :: params) initial (tag miss)
    let input ← confirm p env collection items
    let start ← confirm p env seed (tag miss)
    let yes ← checkIter p env item acc ss ret outer helper true
    let no ← checkIter p env item acc ss ret outer helper false
    let final ← confirm p ((result, .text "#acc") :: env) out (.text "#acc")
    return ⟨(), fun rows query key valid => by
      let values := Result.list (rows.map Row.value)
      let found := rows.foldl (update hit miss query key) (tag miss)
      let σ := slot values query key found found (fun _ => .number 0)
      have loop := fold p xs q k l s miss hit item acc helper ss ret outer inner
        (by intro b; cases b; exact no.property; exact yes.property)
        f hf search values query key rows valid (tag miss)
      exact .bind (coll.property σ) (.bind (base.property σ)
        (.fold (input.property σ) rfl (start.property σ) loop (.ret (final.property σ))))⟩
  | _, _, _ => throw "expected a three-parameter lookup fold"

def certify (fn helper : String) (outer inner : Result) (hit miss : String) :
    Except String { _u : Unit // ∃ g, p.functions.find? (·.name == fn) = some g ∧
      Searches p g.params g.steps g.returnValue outer inner hit miss } := do
  match hg : p.functions.find? (·.name == fn), hf : p.functions.find? (·.name == helper) with
  | some g, some f =>
    let innerProof ← Membership.certify p inner hit miss f.params f.steps f.returnValue
    let proof ← checkFold p helper outer inner hit miss f hf innerProof.property g.params g.steps g.returnValue
    return ⟨(), g, hg, proof.property⟩
  | _, _ => throw "missing lookup or membership function"

end Buttermilk.LastLookup
