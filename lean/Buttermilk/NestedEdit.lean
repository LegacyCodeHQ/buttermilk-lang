import Buttermilk.Selective

namespace Buttermilk.NestedEdit
open IR Symbolic

structure Child where
  key : String
  payload : Sub

structure Parent where
  key : String
  payload : Sub
  children : List Child

def childRow (pattern : Result) (x : Child) (v : Result) : Result :=
  inst (fun k => if k = "$key" then .text x.key else if k = "$value" then v else x.payload k) pattern

def original (pattern : Result) (x : Child) := childRow pattern x (x.payload "$value")

def edit (pattern : Result) (query : String) (choice : Result) (x : Child) :=
  if x.key == query then childRow pattern x choice else original pattern x

def parentRow (pattern : Result) (r : Parent) (children : List Result) :=
  inst (fun k => if k = "$key" then .text r.key else if k = "$children" then .list children
    else r.payload k) pattern

def before (outer inner : Result) (r : Parent) :=
  parentRow outer r (r.children.map (original inner))

def after (outer inner : Result) (path query : String) (choice : Result) (r : Parent) :=
  if r.key == path then parentRow outer r (r.children.map (edit inner query choice))
  else before outer inner r

mutual
private theorem compose (σ τ : Sub) (r : Result) :
    inst σ (inst τ r) = inst (fun k => inst σ (τ k)) r := by
  cases r with
  | parts fs | tag _ fs => simp only [inst, composeEnv]
  | list xs => simp only [inst, composeList]
  | _ => rfl

private theorem composeEnv (σ τ : Sub) (env : Env) :
    instEnv σ (instEnv τ env) = instEnv (fun k => inst σ (τ k)) env := by
  cases env with
  | nil => rfl
  | cons x xs =>
    obtain ⟨k, v⟩ := x
    simp only [instEnv, compose, composeEnv]

private theorem composeList (σ τ : Sub) (xs : List Result) :
    instList σ (instList τ xs) = instList (fun k => inst σ (τ k)) xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [instList, compose, composeList]
end

private def mark (c : Char) (s : String) := String.ofList (c :: s.toList)

private def childPattern (inner : Result) (changed : Bool) :=
  inst (fun k => if k = "$key" then .text "$key" else if k = "$value" && changed then
    .text "$choice" else .text (mark 'i' k)) inner

private def capture : Sub := fun k =>
  if k = "#query" then .text "#needle" else if k = "#choice" then .text "$choice"
  else .text (mark 'o' k)

private def childSub (σ : Sub) (x : Child) (a z : Result) : Sub := fun k =>
  if k = "$key" then .text x.key else if k = "#needle" then σ "#query"
  else if k = "$choice" then σ "#choice" else if k = "#acc" then a else if k = "#out" then z
  else match k.toList with
    | 'i' :: rest => x.payload (String.ofList rest)
    | _ :: rest => σ (String.ofList rest)
    | [] => .number 0

private theorem childKeys (σ : Sub) (x : Child) (a z : Result) (k : String) :
    childSub σ x a z (mark 'i' k) = x.payload k ∧ childSub σ x a z (mark 'o' k) = σ k := by
  simp [childSub, mark, ← String.toList_inj]

private theorem captured (σ : Sub) (x : Child) (a z : Result) (env : Env) :
    instEnv (childSub σ x a z) (instEnv capture env) = instEnv σ env := by
  rw [composeEnv]
  congr 1
  funext k
  unfold capture
  split
  · subst k; rfl
  split
  · subst k; rfl
  exact (childKeys σ x a z k).2

private theorem childInst (σ : Sub) (x : Child) (a z inner : Result) (changed : Bool) :
    inst (childSub σ x a z) (childPattern inner changed) =
      (if changed then childRow inner x (σ "#choice") else original inner x) := by
  unfold childPattern
  rw [compose]
  cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte, original, childRow]
  all_goals
    congr 1
    funext k
    by_cases h : k = "$key"
    · subst k; rfl
    by_cases v : k = "$value"
    · subst k; first | rfl | exact (childKeys σ x a z "$value").1
    simp only [h, v, Bool.false_eq_true, ↓reduceIte, decide_false, Bool.false_and]
    exact (childKeys σ x a z k).1

variable (p : Program)

private theorem children (inner : Result) (env : Env) (item acc : String)
    (steps : List IR.Step) (ret : Expr)
    (step : ∀ b, Selective.Iter p (instEnv capture env) item acc steps ret
      (childPattern inner false) (childPattern inner true) false b)
    (σ : Sub) (query : String) (q : σ "#query" = .text query) (xs : List Child) (a : List Result) :
    EvalFoldIR p (instEnv σ env) item acc steps ret (.items (xs.map (original inner))) (.list a)
      (.list (a ++ xs.map (edit inner query (σ "#choice")))) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    exact .done rfl
  | cons x xs ih =>
    let z := Result.list (appendItem a (edit inner query (σ "#choice") x))
    let sub := childSub σ x (.list a) z
    have cmp : Op.test .equal (sub "$key") (sub "#needle") = (x.key == query) := by
      change Op.test .equal (.text x.key) (σ "#query") = _
      simp [q, Op.test]
    have ev := step _ sub cmp a rfl (by
      change z = _
      unfold z sub
      cases h : x.key == query <;> simp [edit, h, childInst])
    unfold sub at ev
    rw [childInst, captured, Bool.and_false] at ev
    have tail := ih (appendItem a (edit inner query (σ "#choice") x))
    simp only [appendItem, List.append_assoc, List.singleton_append] at tail
    exact .next rfl ev tail

private def parentPattern (outer : Result) (changed : Bool) :=
  inst (fun k => if k = "$key" then .text "$key" else if k = "$children" then
    .text (if changed then "#edited" else "#children") else .text (mark 'p' k)) outer

private def hitContext (outer : Result) : Context :=
  { comparison := some true, append := some (.text "#acc", parentPattern outer true, .text "#out") }

private def Hit (outer inner : Result) (env : Env) (ss : List IR.Step) (ret : Expr) :=
  ∀ σ : Sub, Premise p (hitContext outer) σ → ∀ (xs : List Child) (query : String),
    σ "#query" = .text query → σ "#children" = .list (xs.map (original inner)) →
    σ "#edited" = .list (xs.map (edit inner query (σ "#choice"))) →
    EvalBodyIR p (instEnv σ env) ss ret (σ "#out")

private def checkHit (outer inner : Result) : (fuel : Nat) → (env : Env) →
    (ss : List IR.Step) → (ret : Expr) → Except String { _u : Unit // Hit p outer inner env ss ret }
  | 0, _, _, _ => .error "nested edit depth"
  | n+1, env, .bind name _ _ e :: rest, ret => do
    let x ← expr p (hitContext outer) n env e
    let later ← checkHit outer inner n ((name, x.val) :: env) rest ret
    return ⟨(), fun σ h xs q query before after =>
      .bind (x.property σ h) (later.property σ h xs q query before after)⟩
  | n+1, env, .select name _ _ e arms :: rest, ret => do
    let x ← expr p (hitContext outer) n env e
    match hx : x.val with
    | .tag tag _ =>
      match ha : arms.find? (·.1 == tag) with
      | none => throw "missing edit arm"
      | some arm =>
        let active ← checkHit outer inner n env arm.2.1 arm.2.2
        let later ← body p (hitContext outer) n ((name, .text "#out") :: env) rest ret
        if ok : later.val.1 = [] ∧ later.val.2 = .text "#out" then
          return ⟨(), fun σ h xs q query before after => by
            have ev := x.property σ h
            rw [hx, inst] at ev
            have tail := (later.property σ h).2 ok.1
            rw [ok.2] at tail
            exact .select ev ha (active.property σ h xs q query before after) tail⟩
        throw "unexpected edit result"
    | _ => throw "opaque edit subject"
  | n+1, env, .fold name _ _ collection item _ acc seed ss last :: rest, ret => do
    let src ← Membership.confirm p env collection (.text "#children")
    let zero ← Membership.confirm p env seed (.list [])
    let yes ← Selective.checkIter p (instEnv capture env) item acc ss last
      (childPattern inner false) (childPattern inner true) false true
    let no ← Selective.checkIter p (instEnv capture env) item acc ss last
      (childPattern inner false) (childPattern inner true) false false
    let later ← body p (hitContext outer) n ((name, .text "#edited") :: env) rest ret
    if ok : later.val.1 = [] ∧ later.val.2 = .text "#out" then
      return ⟨(), fun σ h xs q query before after => by
        have input := src.property σ
        rw [inst, before] at input
        have tail := (later.property σ h).2 ok.1
        rw [ok.2, instEnv, inst, after] at tail
        have loop := children p inner env item acc ss last
          (by intro b; cases b; exact no.property; exact yes.property) σ q query xs []
        exact .fold input rfl (zero.property σ) loop tail⟩
    throw "unexpected parent append"
  | _, _, _, _ => .error "missing child fold"

private def sub (r : Parent) (xs : Result) (path query : String) (choice : Result)
    (input edited : List Result) (a z : Result) : Sub := fun k =>
  if k = "#items" then xs else if k = "#needle" then .text path
  else if k = "#query" then .text query else if k = "#choice" then choice
  else if k = "$key" then .text r.key else if k = "#children" then .list input
  else if k = "#edited" then .list edited else if k = "#acc" then a else if k = "#out" then z
  else r.payload (String.ofList k.toList.tail)

private theorem parentInst (r : Parent) (xs : Result) (path query : String) (choice : Result)
    (input edited : List Result) (a z outer : Result) (changed : Bool) :
    inst (sub r xs path query choice input edited a z) (parentPattern outer changed) =
    parentRow outer r (if changed then edited else input) := by
  unfold parentPattern parentRow
  rw [compose]
  congr 1
  funext k
  by_cases h : k = "$key"
  · subst k; rfl
  by_cases v : k = "$children"
  · subst k; cases changed <;> rfl
  simp [h, v, inst, sub, mark, ← String.toList_inj]

private def args := [Result.text "#items", .text "#needle", .text "#query", .text "#choice"]
private def scope (params : Selective.Params) (l s : String) :=
  (s, Result.list []) :: (l, .text "#items") :: bindNames params args

private theorem parents (outer inner : Result) (params : Selective.Params) (l s item acc : String)
    (steps : List IR.Step) (ret : Expr)
    (yes : Hit p outer inner ((acc, .text "#acc") :: (item, parentPattern outer false) ::
      scope params l s) steps ret)
    (no : Selective.Iter p (scope params l s) item acc steps ret (parentPattern outer false)
      (parentPattern outer false) false false)
    (xs : Result) (path query : String) (choice : Result) (rows : List Parent) (a : List Result) :
    EvalFoldIR p ((s, .list []) :: (l, xs) :: bindNames params [xs, .text path, .text query, choice])
      item acc steps ret (.items (rows.map (before outer inner))) (.list a)
      (.list (a ++ rows.map (after outer inner path query choice))) := by
  induction rows generalizing a with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    exact .done rfl
  | cons r rs ih =>
    let input := r.children.map (original inner)
    let edited := r.children.map (edit inner query choice)
    let z := Result.list (appendItem a (after outer inner path query choice r))
    let σ := sub r xs path query choice input edited (.list a) z
    have envEq : instEnv σ (scope params l s) =
        (s, .list []) :: (l, xs) :: bindNames params [xs, .text path, .text query, choice] := by
      simp [scope, bindInst, args, instEnv, instList, inst, σ, sub]
    have row : inst σ (parentPattern outer false) = before outer inner r :=
      parentInst r xs path query choice input edited (.list a) z outer false
    have result : EvalBodyIR p ((acc, .list a) :: (item, before outer inner r) ::
      (s, .list []) :: (l, xs) :: bindNames params [xs, .text path, .text query, choice]) steps ret z := by
      have cmp : Op.test .equal (σ "$key") (σ "#needle") = (r.key == path) := by
        simp [σ, sub, Op.test]
      cases eq : r.key == path with
      | false =>
        have ev := no σ (cmp.trans eq) a rfl (by
          rw [ite_eq_right (by decide : ¬ false = true), row]
          change z = _
          simp [z, after, eq])
        rw [row, envEq] at ev
        exact ev
      | true =>
        have repl : inst σ (parentPattern outer true) = after outer inner path query choice r := by
          rw [after, eq, ite_eq_left rfl]
          exact parentInst r xs path query choice input edited (.list a) z outer true
        have pre : Premise p (hitContext outer) σ := by
          simp [Premise, hitContext, cmp, eq, inst, repl]
          exact ⟨a, rfl, rfl⟩
        have ev := yes σ pre r.children query rfl rfl rfl
        rw [instEnv, instEnv, row, envEq] at ev
        exact ev
    have tail := ih (appendItem a (after outer inner path query choice r))
    simp only [appendItem, List.append_assoc, List.singleton_append] at tail
    exact .next rfl result tail

def Edits (outer inner : Result) (params : Selective.Params) (ss : List IR.Step) (ret : Expr) :=
  ∀ (rows : List Parent) (path query : String) (choice : Result),
    EvalBodyIR p (bindNames params [.list (rows.map (before outer inner)), .text path, .text query, choice])
      ss ret (.list (rows.map (after outer inner path query choice)))

def certify (outer inner : Result) (params : Selective.Params) :
    (ss : List IR.Step) → (ret : Expr) → Except String { _u : Unit // Edits p outer inner params ss ret }
  | [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc seed steps last], ret => do
    if params.length != 4 then throw "expected list, two keys and replacement"
    let base := bindNames params args
    let env := scope params l s
    let coll ← Membership.confirm p base source (.text "#items")
    let zero ← Membership.confirm p ((l, .text "#items") :: base) initial (.list [])
    let input ← Membership.confirm p env collection (.text "#items")
    let start ← Membership.confirm p env seed (.list [])
    let yes ← checkHit p outer inner 256
      ((acc, .text "#acc") :: (item, parentPattern outer false) :: env) steps last
    let no ← Selective.checkIter p env item acc steps last
      (parentPattern outer false) (parentPattern outer false) false false
    let final ← Membership.confirm p ((result, .text "#out") :: env) ret (.text "#out")
    return ⟨(), fun rows path query choice => by
      let xs := Result.list (rows.map (before outer inner))
      let σ := sub ⟨"", fun _ => .number 0, []⟩ xs path query choice [] [] (.list [])
        (.list (rows.map (after outer inner path query choice)))
      have loop := parents p outer inner params l s item acc steps last yes.property no.property
        xs path query choice rows []
      have eq : bindNames params [xs, .text path, .text query, choice] = instEnv σ base := by
        simp [base, bindInst, args, inst, σ, sub]
      rw [eq] at loop ⊢
      exact .bind (coll.property σ) (.bind (zero.property σ)
        (.fold (input.property σ) rfl (start.property σ) loop (.ret (final.property σ))))⟩
  | _, _ => throw "expected a nested edit fold"

end Buttermilk.NestedEdit
