import Buttermilk.Symbolic

namespace Buttermilk.Membership
open IR Symbolic

abbrev Rows := List (String × Result)

def slot (items : Result) (needle : String) (acc : Result) (σ : Sub) : Sub :=
  fun key => if key = "#items" then items else if key = "#needle" then .text needle
    else if key = "#acc" then acc else σ key

/-- An item can have arbitrary payloads. The key is the template's text field. -/
def Fits (pattern : Result) (entry : String × Result) : Prop :=
  ∃ σ : Sub, σ "$key" = .text entry.1 ∧
    ∀ items needle acc, inst (slot items needle acc σ) pattern = entry.2

def tag (name : String) : Result := .tag name []

def scope (xs needle listVar seedVar miss : String) : Env :=
  [(seedVar, tag miss), (listVar, .text "#items"), (xs, .text "#items"), (needle, .text "#needle")]

private theorem premise (p : Program) (σ : Sub) (b : Bool)
    (h : Op.test .equal (σ "$key") (σ "#needle") = b) :
    Premise p { comparison := some b } σ := by
  simp [Premise, h]

variable (p : Program)

def Iteration (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (pattern : Result) (hit : String) (b : Bool) : Prop :=
  ∀ σ : Sub, Op.test .equal (σ "$key") (σ "#needle") = b →
    EvalBodyIR p ((acc, σ "#acc") :: (item, inst σ pattern) :: instEnv σ env)
      steps ret (if b then tag hit else σ "#acc")

def checkIteration (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (pattern : Result) (hit : String) (b : Bool) :
    Except String { _u : Unit // Iteration p env item acc steps ret pattern hit b } := do
  let v ← body p { comparison := some b } 256
    ((acc, .text "#acc") :: (item, pattern) :: env) steps ret
  if ok : v.val.1 = [] ∧ v.val.2 = (if b then tag hit else .text "#acc") then
    return ⟨(), fun σ h => by
      have ev := (v.property σ (premise p σ b h)).2 ok.1
      rw [ok.2] at ev
      cases b <;> exact ev⟩
  throw "membership step must return the hit tag on equality and the previous value otherwise"

private theorem scope_eq (xs needle listVar seedVar miss : String) (items : Result)
    (query : String) (state : Result) (σ : Sub) :
    instEnv (slot items query state σ) (scope xs needle listVar seedVar miss) =
    [(seedVar, tag miss), (listVar, items), (xs, items), (needle, .text query)] := by
  simp [instEnv, inst, scope, slot, tag]

theorem fold (xs needle listVar seedVar miss item acc : String) (steps : List IR.Step)
    (ret : Expr) (pattern : Result) (hit : String)
    (step : ∀ b, Iteration p (scope xs needle listVar seedVar miss) item acc steps ret pattern hit b)
    (items : Result) (query : String) (rows : Rows)
    (valid : ∀ e ∈ rows, Fits pattern e) (state : Result) :
    EvalFoldIR p [(seedVar, tag miss), (listVar, items), (xs, items), (needle, .text query)]
      item acc steps ret (.items (rows.map Prod.snd)) state
      (if query ∈ rows.map Prod.fst then tag hit else state) := by
  induction rows generalizing state with
  | nil =>
    simp only [List.map_nil, List.not_mem_nil, ↓reduceIte]
    exact .done rfl
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    obtain ⟨σ, keyEq, shape⟩ := valid (key, value) (by simp)
    let sub := slot items query state σ
    have cmp : Op.test .equal (sub "$key") (sub "#needle") = (key == query) := by
      simp [sub, slot, keyEq, Op.test]
    have ev := step _ sub cmp
    rw [shape items query state, scope_eq] at ev
    have tail := ih (fun e h => valid e (by simp [h])) (if key == query then tag hit else state)
    have same : (if query ∈ rest.map Prod.fst then tag hit else
        if key == query then tag hit else state) =
        (if query ∈ ((key, value) :: rest).map Prod.fst then tag hit else state) := by
      by_cases h : key = query
      · subst key; simp
      · simp only [List.map_cons, List.mem_cons, beq_eq_false_iff_ne.mpr h]; grind
    rw [← same]
    exact .next rfl ev tail

theorem append_key (rows : Rows) (key : String) (value : Result)
    (fresh : key ∉ rows.map Prod.fst) (unique : (rows.map Prod.fst).Nodup) :
    key ∈ (appendItem rows (key, value)).map Prod.fst ∧
      ((appendItem rows (key, value)).map Prod.fst).Nodup := by
  simp [appendItem, List.nodup_append, unique, fresh]
  exact fun a h mem eq => fresh (List.mem_map.mpr ⟨(a,h), mem, eq⟩)

private def confirm (env : Env) (e : Expr) (v : Result) :
    Except String { _u : Unit // ∀ σ, EvalIR p (instEnv σ env) e (inst σ v) } := do
  let r ← expr p {} 64 env e
  if eq : r.val = v then
    return ⟨(), fun σ => by rw [← eq]; exact r.property σ (by simp [Premise])⟩
  throw "unexpected membership input, seed or return value"

def Searches (params : List (String × String)) (steps : List IR.Step) (ret : Expr)
    (pattern : Result) (hit miss : String) : Prop :=
  ∀ (rows : Rows) (query : String), (∀ e ∈ rows, Fits pattern e) →
    EvalBodyIR p (bindNames params [.list (rows.map Prod.snd), .text query]) steps ret
      (if query ∈ rows.map Prod.fst then tag hit else tag miss)

def certify (pattern : Result) (hit miss : String) :
    (params : List (String × String)) → (steps : List IR.Step) → (ret : Expr) →
    Except String { _u : Unit // Searches p params steps ret pattern hit miss }
  | [(xs, _), (needle, _)], [.bind listVar _ _ source, .bind seedVar _ _ initial,
      .fold result _ _ collection item _ acc seed steps ret], out => do
    let items := Result.text "#items"
    let key := Result.text "#needle"
    let params := [(xs, items), (needle, key)]
    let env := scope xs needle listVar seedVar miss
    let coll ← confirm p params source items
    let base ← confirm p ((listVar, items) :: params) initial (tag miss)
    let input ← confirm p env collection items
    let start ← confirm p env seed (tag miss)
    let equal ← checkIteration p env item acc steps ret pattern hit true
    let different ← checkIteration p env item acc steps ret pattern hit false
    let final ← confirm p ((result, .text "#acc") :: env) out (.text "#acc")
    return ⟨(), fun rows query valid => by
      let values := Result.list (rows.map Prod.snd)
      let found := if query ∈ rows.map Prod.fst then tag hit else tag miss
      let σ := slot values query found (fun _ => .number 0)
      have loop := fold p xs needle listVar seedVar miss item acc steps ret pattern hit
        (by intro b; cases b; exact different.property; exact equal.property) values query rows valid (tag miss)
      exact .bind (coll.property σ) (.bind (base.property σ)
        (.fold (input.property σ) rfl (start.property σ) loop (.ret (final.property σ))))⟩
  | _, _, _ => throw "expected a two-parameter membership fold"

/-- A miss followed by appending an item with the requested key turns
the actual IR search into a hit and preserves distinctness when present. -/
theorem afterAppend {params : List (String × String)} {steps : List IR.Step} {out : Expr}
    {pattern : Result} {hit miss : String} (distinctTags : hit ≠ miss)
    (search : Searches p params steps out pattern hit miss)
    (rows : Rows) (key : String) (value : Result)
    (valid : ∀ e ∈ rows, Fits pattern e) (newItem : Fits pattern (key, value))
    (absent : EvalBodyIR p (bindNames params [.list (rows.map Prod.snd), .text key])
      steps out (tag miss)) :
    EvalBodyIR p (bindNames params [.list (appendItem (rows.map Prod.snd) value), .text key])
      steps out (tag hit) ∧
    ((rows.map Prod.fst).Nodup → (appendItem (rows.map Prod.fst) key).Nodup) := by
  have fresh : key ∉ rows.map Prod.fst := by
    intro mem
    have same := evalBodyIR_det (search rows key valid) absent
    simp [mem, tag, distinctTags] at same
  constructor
  · have run := search (appendItem rows (key, value)) key (by
      intro e member
      simp only [appendItem, List.mem_append, List.mem_singleton] at member
      rcases member with h | rfl
      · exact valid _ h
      · exact newItem)
    simpa [appendItem] using run
  · intro unique
    simpa [appendItem] using (append_key rows key value fresh unique).2

end Buttermilk.Membership
