import Buttermilk.Membership

namespace Buttermilk.NestedChange
open IR Symbolic
open _root_.Buttermilk.Membership (confirm tag)

abbrev Cases := List (Result × Bool)

structure Child where
  key : String
  value : Result
  active : Bool

structure Parent where
  key : String
  value : Result
  children : List Child

def qualifies (q : String) (c : Child) := c.key == q && c.active

def contains (k q : String) (r : Parent) := r.key == k && r.children.any (qualifies q)

-- An inner row's payload can vary independently of the enclosing scope.
def Children (env : Env) (patterns : Cases) (σ : Sub) (q : String) (cs : List Child) :=
  ∀ c ∈ cs, ∀ a : Result, ∃ (pat : Result) (τ : Sub),
    (pat, c.active) ∈ patterns ∧ instEnv τ env = instEnv σ env ∧ inst τ pat = c.value ∧
    τ "$key" = .text c.key ∧ τ "#needle" = .text q ∧ τ "#acc" = a

def Facts (env : Env) (patterns : Cases) (hit : String) (σ : Sub)
    (r : Parent) (k q : String) (state : Result) :=
  σ "$parent" = .text r.key ∧ σ "#path" = .text k ∧
  σ "$children" = .list (r.children.map Child.value) ∧ σ "#state" = state ∧
  σ "#final" = (if r.children.any (qualifies q) then tag hit else state) ∧
  Children env patterns σ q r.children

variable (p : Program)

def ChildStep (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (pattern : Result) (hit : String) (active b : Bool) : Prop :=
  ∀ σ : Sub, Op.test .equal (σ "$key") (σ "#needle") = b →
    EvalBodyIR p ((acc, σ "#acc") :: (item, inst σ pattern) :: instEnv σ env)
      steps ret (if b && active then tag hit else σ "#acc")

def checkChild (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (pattern : Result) (hit : String) (active b : Bool) :
    Except String { _u : Unit // ChildStep p env item acc steps ret pattern hit active b } := do
  let v ← body p { comparison := some b } 256
    ((acc, .text "#acc") :: (item, pattern) :: env) steps ret
  if ok : v.val.1 = [] ∧ v.val.2 = (if b && active then tag hit else .text "#acc") then
    return ⟨(), fun σ h => by
      have ev := (v.property σ (by simp [Premise, h])).2 ok.1
      rw [ok.2] at ev
      cases b <;> cases active <;> exact ev⟩
  throw "unexpected child classifier or accumulator"

def Inner (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr)
    (hit : String) (patterns : Cases) :=
  ∀ pat active, (pat, active) ∈ patterns → ∀ b : Bool,
    ChildStep p env item acc ss ret pat hit active b

def checkInner (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr)
    (hit : String) : (patterns : Cases) →
    Except String { _u : Unit // Inner p env item acc ss ret hit patterns }
  | [] => return ⟨(), fun _ _ h => by cases h⟩
  | (pat, active) :: rest => do
    let yes ← checkChild p env item acc ss ret pat hit active true
    let no ← checkChild p env item acc ss ret pat hit active false
    let tail ← checkInner env item acc ss ret hit rest
    return ⟨(), fun v a mem b => by
      rcases List.mem_cons.mp mem with eq | h
      · cases eq
        cases b
        exact no.property
        exact yes.property
      · exact tail.property v a h b⟩

private theorem combine (a b : Bool) (hit state : Result) :
    (if (a || b) then hit else state) = (if b then hit else if a then hit else state) := by
  cases a <;> cases b <;> rfl

theorem innerFold (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr)
    (hit : String) (patterns : Cases) (step : Inner p env item acc ss ret hit patterns)
    (σ : Sub) (q : String) (cs : List Child) (valid : Children env patterns σ q cs) (a : Result) :
    EvalFoldIR p (instEnv σ env) item acc ss ret (.items (cs.map Child.value)) a
      (if cs.any (qualifies q) then tag hit else a) := by
  induction cs generalizing a with
  | nil => exact .done rfl
  | cons c cs ih =>
    obtain ⟨pat, τ, mem, scope, value, key, needle, seed⟩ := valid c (by simp) a
    have cmp : Op.test .equal (τ "$key") (τ "#needle") = (c.key == q) := by
      simp [key, needle, Op.test]
    have ev := step pat c.active mem _ τ cmp
    rw [value, scope, seed] at ev
    have tail := ih (fun e h => valid e (by simp [h])) (if qualifies q c then tag hit else a)
    have eq : (if (c :: cs).any (qualifies q) then tag hit else a) =
        (if cs.any (qualifies q) then tag hit else if qualifies q c then tag hit else a) := by
      simp only [List.any_cons]
      exact combine _ _ _ _
    rw [eq]
    exact .next rfl ev tail

def OnMatch (env : Env) (patterns : Cases) (hit : String) (ss : List IR.Step) (ret : Expr) :=
  ∀ σ r k q state, Facts env patterns hit σ r k q state →
    EvalBodyIR p (instEnv σ env) ss ret (σ "#final")

private theorem extend {env : Env} {patterns : Cases} {hit : String} {σ : Sub}
    {r : Parent} {k q : String} {state : Result} (facts : Facts env patterns hit σ r k q state)
    (n : String) {v : Result} {e : Expr}
    (ev : ∀ τ, EvalIR p (instEnv τ env) e (inst τ v)) :
    Facts ((n, v) :: env) patterns hit σ r k q state := by
  obtain ⟨a,b,c,d,f,g⟩ := facts
  refine ⟨a,b,c,d,f,?_⟩
  intro child mem seed
  obtain ⟨pat, τ, h, eq, rest⟩ := g child mem seed
  have run := ev τ
  rw [eq] at run
  exact ⟨pat, τ, h, by simp only [instEnv, eq, evalIR_det run (ev σ)], rest⟩

def checkMatch (env : Env) (patterns : Cases) (hit : String) :
    (ss : List IR.Step) → (ret : Expr) →
    Except String { _u : Unit // OnMatch p env patterns hit ss ret }
  | [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc seed ss ret], out => do
    let xs := Result.text "$children"
    let a := Result.text "#state"
    let base := (l, xs) :: env
    let inner := (s, a) :: base
    let coll ← confirm p env source xs
    let zero ← confirm p base initial a
    let input ← confirm p inner collection xs
    let start ← confirm p inner seed a
    let step ← checkInner p inner item acc ss ret hit patterns
    let final ← confirm p ((result, .text "#final") :: inner) out (.text "#final")
    return ⟨(), fun σ r k q state h => by
      have facts := extend p (extend p h l coll.property) s zero.property
      obtain ⟨_,_,children,initialState,last,valid⟩ := facts
      have loop := innerFold p inner item acc ss ret hit patterns step.property σ q r.children valid state
      rw [← last] at loop
      have src := input.property σ
      have first := start.property σ
      rw [inst, children] at src
      rw [inst, initialState] at first
      exact .bind (coll.property σ) (.bind (zero.property σ)
        (.fold src rfl first loop (.ret (final.property σ))))⟩
  | _, _ => throw "expected an inner fold seeded by the outer accumulator"

def Outer (env : Env) (patterns : Cases) (hit : String) (ss : List IR.Step) (ret : Expr) :=
  ∀ σ r k q state, Facts env patterns hit σ r k q state →
    EvalBodyIR p (instEnv σ env) ss ret (if contains k q r then tag hit else state)

def checkOuter (patterns : Cases) (hit : String) : (env : Env) →
    (ss : List IR.Step) → (ret : Expr) → Except String { _u : Unit // Outer p env patterns hit ss ret }
  | env, .bind n _ _ e :: rest, ret => do
    let x ← expr p {} 64 env e
    let v ← checkOuter patterns hit ((n, x.val) :: env) rest ret
    return ⟨(), fun σ r k q state h => by
      have run := fun τ => x.property τ (by simp [Premise])
      exact .bind (run σ) (v.property σ r k q state (extend p h n run))⟩
  | env, [.select n ty at_ (.comparison .equal left right) arms], ret => do
    let x ← confirm p env left (.text "$parent")
    let y ← confirm p env right (.text "#path")
    match ha : arms.find? (·.1 == "holds"), hb : arms.find? (·.1 == "fails") with
    | some yes, some no =>
      let a ← checkMatch p env patterns hit yes.2.1 yes.2.2
      let b ← body p {} 64 env no.2.1 no.2.2
      if ok : b.val.1 = [] ∧ b.val.2 = .text "#state" then
        let pass ← confirm p ((n, .text "#final") :: env) ret (.text "#final")
        let skip ← confirm p ((n, .text "#state") :: env) ret (.text "#state")
        return ⟨(), fun σ r k q state h => by
          have test := EvalIR.comparison (operator := .equal) (x.property σ) (y.property σ)
          simp only [inst, h.1, h.2.1, conditionTag, Op.test] at test
          cases same : r.key == k with
          | true =>
            simp only [same, ↓reduceIte] at test
            have ev := EvalBodyIR.select (type := ty) (at_ := at_) test ha (a.property σ r k q state h) (.ret (pass.property σ))
            rw [show inst σ (.text "#final") = σ "#final" by rfl, h.2.2.2.2.1] at ev
            simpa only [contains, same, Bool.true_and] using ev
          | false =>
            simp only [same, Bool.false_eq_true, ↓reduceIte] at test
            have arm := (b.property σ (by simp [Premise])).2 ok.1
            rw [ok.2] at arm
            have ev := EvalBodyIR.select (type := ty) (at_ := at_) test hb arm (.ret (skip.property σ))
            rw [inst, h.2.2.2.1] at ev
            simpa only [contains, same, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using ev⟩
      throw "outer miss must keep the previous answer"
    | _, _ => throw "missing comparison arm"
  | _, _, _ => throw "expected an outer text comparison"

def scope (xs k q l s miss : String) : Env :=
  [(s, tag miss), (l, .text "#items"), (xs, .text "#items"), (k, .text "#path"), (q, .text "#needle")]

def Fits (outer : Result) (patterns : Cases) (r : Parent) :=
  ∀ (items : Result) (k q : String) (state final : Result), ∃ σ : Sub,
    σ "#items" = items ∧ σ "#path" = .text k ∧ σ "#needle" = .text q ∧
    σ "#state" = state ∧ σ "#final" = final ∧ σ "$parent" = .text r.key ∧
    σ "$children" = .list (r.children.map Child.value) ∧ inst σ outer = r.value ∧
    ∀ c ∈ r.children, ∀ a : Result, ∃ (pat : Result) (τ : Sub),
      (pat, c.active) ∈ patterns ∧ inst τ pat = c.value ∧ τ "$key" = .text c.key ∧
      τ "#acc" = a ∧ τ "#needle" = .text q ∧ τ "#items" = items ∧
      τ "#path" = .text k ∧ τ "#state" = state ∧ inst τ outer = r.value

theorem fold (xs key query l s item acc : String) (ss : List IR.Step) (ret : Expr)
    (outer : Result) (patterns : Cases) (hit miss : String)
    (step : Outer p ((acc, .text "#state") :: (item, outer) :: scope xs key query l s miss)
      patterns hit ss ret)
    (items : Result) (k q : String) (rows : List Parent) (valid : ∀ r ∈ rows, Fits outer patterns r)
    (state : Result) :
    EvalFoldIR p [(s, tag miss), (l, items), (xs, items), (key, .text k), (query, .text q)]
      item acc ss ret (.items (rows.map Parent.value)) state
      (if rows.any (contains k q) then tag hit else state) := by
  induction rows generalizing state with
  | nil => exact .done rfl
  | cons r rs ih =>
    obtain ⟨σ, is, path, needle, seed, result, parent, cs, row, children⟩ :=
      valid r (by simp) items k q state (if r.children.any (qualifies q) then tag hit else state)
    have ev := step σ r k q state ⟨parent, path, cs, seed, result, by
      intro c h a
      obtain ⟨pat, τ, mem, value, ky, init, nd, it, pk, st, rw⟩ := children c h a
      exact ⟨pat, τ, mem, by simp [instEnv, scope, inst, tag, it, pk, nd, st, rw, seed, is, path, needle, row],
        value, ky, nd, init⟩⟩
    simp only [instEnv, scope, inst, tag, seed, is, path, needle, row] at ev
    have tail := ih (fun e h => valid e (by simp [h])) (if contains k q r then tag hit else state)
    have eq : (if (r :: rs).any (contains k q) then tag hit else state) =
        (if rs.any (contains k q) then tag hit else if contains k q r then tag hit else state) := by
      rw [List.any_cons]; exact combine _ _ _ _
    rw [eq]
    exact .next rfl ev tail

def Searches (params : List (String × String)) (ss : List IR.Step) (ret : Expr)
    (outer : Result) (patterns : Cases) (hit miss : String) :=
  ∀ (rows : List Parent) (k q : String), (∀ r ∈ rows, Fits outer patterns r) →
    EvalBodyIR p (bindNames params [.list (rows.map Parent.value), .text k, .text q]) ss ret
      (if rows.any (contains k q) then tag hit else tag miss)

def certify (outer : Result) (patterns : Cases) (hit miss : String) :
    (params : List (String × String)) → (ss : List IR.Step) → (ret : Expr) →
    Except String { _u : Unit // Searches p params ss ret outer patterns hit miss }
  | [(xs, _), (key, _), (query, _)], [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc seed ss ret], out => do
    let items := Result.text "#items"
    let params := [(xs, items), (key, Result.text "#path"), (query, Result.text "#needle")]
    let env := scope xs key query l s miss
    let coll ← confirm p params source items
    let zero ← confirm p ((l, items) :: params) initial (tag miss)
    let input ← confirm p env collection items
    let start ← confirm p env seed (tag miss)
    let step ← checkOuter p patterns hit ((acc, .text "#state") :: (item, outer) :: env) ss ret
    let final ← confirm p ((result, .text "#out") :: env) out (.text "#out")
    return ⟨(), fun rows k q valid => by
      let values := Result.list (rows.map Parent.value)
      let found := if rows.any (contains k q) then tag hit else tag miss
      let σ : Sub := fun n => if n = "#items" then values else if n = "#path" then .text k
        else if n = "#needle" then .text q else found
      have loop := fold p xs key query l s item acc ss ret outer patterns hit miss step.property
        values k q rows valid (tag miss)
      exact .bind (coll.property σ) (.bind (zero.property σ)
        (.fold (input.property σ) rfl (start.property σ) loop (.ret (final.property σ))))⟩
  | _, _, _ => throw "expected a three-parameter nested search"

end Buttermilk.NestedChange
