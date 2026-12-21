import Buttermilk.Membership

namespace Buttermilk.Selective
open IR Symbolic

structure Row where
  key : String
  original : Result
  replacement : Result

def emit (drop : Bool) (query : String) (r : Row) : List Result :=
  if r.key == query then (if drop then [] else [r.replacement]) else [r.original]

def slot (xs : Result) (q : String) (choice a z : Result) (σ : Sub) : Sub :=
  fun k => if k = "#items" then xs else if k = "#needle" then .text q
    else if k = "$choice" then choice else if k = "#acc" then a else if k = "#out" then z else σ k

def Fits (pattern replacement choice : Result) (r : Row) : Prop :=
  ∃ σ : Sub, σ "$key" = .text r.key ∧ ∀ xs q a z,
    let s := slot xs q choice a z σ
    inst s pattern = r.original ∧ inst s replacement = r.replacement

def args := [Result.text "#items", .text "#needle", .text "$choice"]
abbrev Params := List (String × String)

def scope (params : Params) (l s : String) : Env :=
  (s, .list []) :: (l, .text "#items") :: bindNames params args

variable (p : Program)

def Iter (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (pat new : Result) (drop b : Bool) : Prop :=
  ∀ σ : Sub, Op.test .equal (σ "$key") (σ "#needle") = b →
    ∀ a : List Result, σ "#acc" = .list a →
    σ "#out" = .list (appendItem a (inst σ (if b then new else pat))) →
    EvalBodyIR p ((acc, σ "#acc") :: (item, inst σ pat) :: instEnv σ env)
      steps ret (if b && drop then σ "#acc" else σ "#out")

def checkIter (env : Env) (item acc : String) (steps : List IR.Step) (ret : Expr)
    (pat new : Result) (drop b : Bool) :
    Except String { _u : Unit // Iter p env item acc steps ret pat new drop b } := do
  let c : Context := { comparison := some b, append := some (.text "#acc",
    (if b then new else pat), .text "#out") }
  let v ← body p c 256 ((acc, .text "#acc") :: (item, pat) :: env) steps ret
  if ok : v.val.1 = [] ∧ v.val.2 = (if b && drop then .text "#acc" else .text "#out") then
    return ⟨(), fun σ h a ha hz => by
      have pre : Premise p c σ := by
        simp [Premise, c, h, inst, ha, hz]
      have ev := (v.property σ pre).2 ok.1
      rw [ok.2] at ev
      cases b <;> cases drop <;> exact ev⟩
  throw "unexpected selective edit"

def actual (params : Params) (xs : Result) (q : String) (choice : Result) :=
  bindNames params [xs, .text q, choice]

theorem fold (params : Params) (l s item acc : String) (steps : List IR.Step)
    (ret : Expr) (pat new : Result) (drop : Bool)
    (step : ∀ b, Iter p (scope params l s) item acc steps ret pat new drop b)
    (xs : Result) (q : String) (choice : Result) (rows : List Row)
    (valid : ∀ r ∈ rows, Fits pat new choice r) (a : List Result) :
    EvalFoldIR p ((s, .list []) :: (l, xs) :: actual params xs q choice)
      item acc steps ret (.items (rows.map Row.original)) (.list a)
      (.list (a ++ rows.flatMap (emit drop q))) := by
  induction rows generalizing a with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil]
    exact .done rfl
  | cons r rs ih =>
    obtain ⟨σ, hk, shape⟩ := valid r (by simp)
    let z := Result.list (appendItem a (if r.key == q then r.replacement else r.original))
    let sub := slot xs q choice (.list a) z σ
    have cmp : Op.test .equal (sub "$key") (sub "#needle") = (r.key == q) := by
      simp [sub, slot, hk, Op.test]
    obtain ⟨before, after⟩ := shape xs q (.list a) z
    have ev := step _ sub cmp a rfl (by
      change z = _
      unfold z
      split <;> simp_all only [sub])
    have envEq : instEnv sub (scope params l s) =
        (s, .list []) :: (l, xs) :: actual params xs q choice := by
      simp [instEnv, scope, bindInst, args, actual, inst, instList, sub, slot]
    rw [envEq, before] at ev
    have result : EvalBodyIR p ((acc, .list a) :: (item, r.original) ::
        (s, .list []) :: (l, xs) :: actual params xs q choice) steps ret
        (.list (a ++ emit drop q r)) := by
      change EvalBodyIR _ _ _ _ (if (r.key == q) && drop then .list a else z) at ev
      cases drop <;> cases h : r.key == q <;> simpa [emit, z, h, appendItem, sub, slot] using ev
    rw [List.flatMap_cons, ← List.append_assoc]
    exact .next rfl result (ih (fun e m => valid e (by simp [m])) _)

def Edits (params : Params) (steps : List IR.Step) (out : Expr) (pat new : Result) (drop : Bool) :=
  ∀ (rows : List Row) (q : String) (choice : Result), (∀ r ∈ rows, Fits pat new choice r) →
    EvalBodyIR p (actual params (.list (rows.map Row.original)) q choice) steps out
      (.list (rows.flatMap (emit drop q)))

def certify (pat new : Result) (drop : Bool) (params : Params) :
    (steps : List IR.Step) → (out : Expr) →
    Except String { _u : Unit // Edits p params steps out pat new drop }
  | [.bind l _ _ source, .bind s _ _ initial,
      .fold result _ _ collection item _ acc seed steps ret], out => do
    let items := Result.text "#items"
    let base := bindNames params args
    let env := scope params l s
    let coll ← Membership.confirm p base source items
    let zero ← Membership.confirm p ((l, items) :: base) initial (.list [])
    let input ← Membership.confirm p env collection items
    let start ← Membership.confirm p env seed (.list [])
    let yes ← checkIter p env item acc steps ret pat new drop true
    let no ← checkIter p env item acc steps ret pat new drop false
    let final ← Membership.confirm p ((result, .text "#acc") :: env) out (.text "#acc")
    return ⟨(), fun rows q choice valid => by
      let xs := Result.list (rows.map Row.original)
      let σ := slot xs q choice (.list (rows.flatMap (emit drop q))) (.list []) (fun _ => .number 0)
      have loop := fold p params l s item acc steps ret pat new drop
        (by intro b; cases b; exact no.property; exact yes.property) xs q choice rows valid []
      have eq : actual params xs q choice = instEnv σ base := by
        simp [base, bindInst, args, actual, inst, σ, slot]
      rw [eq] at loop ⊢
      exact .bind (coll.property σ) (.bind (zero.property σ)
        (.fold (input.property σ) rfl (start.property σ) loop (.ret (final.property σ))))⟩
  | _, _ => throw "expected a selective fold"

end Buttermilk.Selective
