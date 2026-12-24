import Buttermilk.Symbolic

namespace Buttermilk.Maps
open IR Symbolic

inductive Event where
  | call (value : Call)
  | loop (output : String)
  deriving DecidableEq

structure Plan where
  input : Result
  output : String
  row : Result
  replacement : Result
  events : List Event
  guarded : Bool

abbrev Requirement := Sub → List Answer → List Call → Prop

structure Trace where
  value : Result
  events : List Event
  fits : Requirement

def join (a b : Requirement) : Requirement := fun σ answers calls =>
  ∃ left right, calls = left ++ right ∧ a σ answers left ∧ b σ answers right

structure Row where
  before : Result
  after : Result
  calls : List Call

variable (p : Program)

def Block (c : Context) (env : Env) (ss : List IR.Step) (ret : Expr) (t : Trace) :=
  ∀ σ, Premise p c σ → ∀ replies calls, t.fits σ replies calls →
    RunsBodyIR p replies ret (instEnv σ env) ss calls (inst σ t.value)

def accName (m : Plan) := "#acc" ++ m.output
def outName (m : Plan) := "#out" ++ m.output

def context (m : Plan) (hit : Bool) : Context :=
  { comparison := if m.guarded then some hit else none
    append := some (.text (accName m), if hit || !m.guarded then m.replacement else m.row, .text (outName m)) }

def localEnv (m : Plan) (env : Env) (item acc : String) : Env :=
  (acc, .text (accName m)) :: (item, m.row) :: env

/-- Rows instantiate the declared templates in the same enclosing scope.
Nested expansions supply the calls of one iteration, in order. -/
def Fits (m : Plan) (env : Env) (yes no : Trace) (σ : Sub) (answers : List Answer) (r : Row) :=
  ∀ a : List Result, ∃ (hit : Bool) (τ : Sub),
    (m.guarded = false → hit = true) ∧
    instEnv τ env = instEnv σ env ∧ inst τ m.row = r.before ∧
    inst τ (if hit then m.replacement else m.row) = r.after ∧
    τ (accName m) = .list a ∧ τ (outName m) = .list (appendItem a r.after) ∧
    Premise p (context m hit) τ ∧ (if hit then yes else no).fits τ answers r.calls

def expansion (m : Plan) (env : Env) (yes no : Trace) : Requirement :=
  fun σ answers calls => ∃ rows : List Row,
    inst σ m.input = .list (rows.map Row.before) ∧
    σ m.output = .list (rows.map Row.after) ∧ calls = rows.flatMap Row.calls ∧
    ∀ r ∈ rows, Fits p m env yes no σ answers r

theorem iterations (m : Plan) (env : Env) (item acc : String) (ss : List IR.Step) (ret : Expr)
    (yes no : Trace)
    (step : ∀ hit : Bool, (m.guarded = false → hit = true) →
      Block p (context m hit) (localEnv m env item acc) ss ret (if hit then yes else no))
    (out : yes.value = .text (outName m) ∧ no.value = .text (outName m))
    (σ : Sub) (answers : List Answer) (rows : List Row)
    (valid : ∀ r ∈ rows, Fits p m env yes no σ answers r) (a : List Result) :
    RunsFoldIR p answers (instEnv σ env) item acc ss ret (.items (rows.map Row.before))
      (.list a) (rows.flatMap Row.calls) (.list (a ++ rows.map Row.after)) := by
  induction rows generalizing a with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    exact .done rfl
  | cons r rs ih =>
    obtain ⟨hit, τ, allowed, scope, before, _, seed, result, pre, effects⟩ :=
      valid r (by simp) a
    have ev := step hit allowed τ pre answers r.calls effects
    have value : (if hit then yes else no).value = .text (outName m) := by
      cases hit
      exact out.2
      exact out.1
    simp only [value, localEnv, instEnv, inst, scope, before, seed, result] at ev
    have tail := ih (fun e h => valid e (by simp [h])) (appendItem a r.after)
    simp only [appendItem, List.append_assoc, List.singleton_append] at tail
    exact .next rfl ev tail

abbrev Check (c : Context) (env : Env) (ss : List IR.Step) (ret : Expr) :=
  Except String { t : Trace // Block p c env ss ret t }

structure Case where
  row : Result
  before : Result
  after : Result
  events : List Event
  ctx : Context
  replies : List (Call × Result)

structure Loop where
  label : String
  source : Result
  seed : Result
  target : Result
  rules : List Case

/-- Each iteration may instantiate fresh symbols, but its enclosing scope,
platform answers and incoming accumulator must agree with the prior run. -/
inductive Chain (rules : List (Case × Trace)) (env actual : Env) (a : List Answer) :
    List Result → Result → List Call → Result → Prop where
  | empty : Chain rules env actual a [] v [] v
  | step (r : Case) (t : Trace) (σ : Sub) :
    (r, t) ∈ rules → instEnv σ env = actual → Premise p r.ctx σ → t.fits σ a calls →
    Chain rules env actual a xs (inst σ r.after) rest final →
    Chain rules env actual a (inst σ r.row :: xs) (inst σ r.before) (calls ++ rest) final

def ValidCase (env : Env) (item acc : String) (ss : List IR.Step) (last : Expr)
    (r : Case) (t : Trace) :=
  t.value = r.after ∧ Block p r.ctx ((acc, r.before) :: (item, r.row) :: env) ss last t

/-- Any finite chain of checked transitions executes the entire fold. -/
theorem executeChain (env actual : Env) (item acc : String) (ss : List IR.Step) (last : Expr)
    (rules : List (Case × Trace)) (ok : ∀ pair ∈ rules, ValidCase p env item acc ss last pair.1 pair.2)
    (a : List Answer) (xs : List Result) (seed : Result) (calls : List Call) (final : Result)
    (h : Chain p rules env actual a xs seed calls final) :
    RunsFoldIR p a actual item acc ss last (.items xs) seed calls final := by
  induction h with
  | empty => exact .done rfl
  | step r t σ mem scope pre fit _ ih =>
    obtain ⟨eq, block⟩ := ok (r,t) mem
    change t.value = r.after at eq
    have ev := block σ pre a _ fit
    simp only [instEnv, scope, eq] at ev
    exact .next rfl ev ih

abbrev Runner := List (Call × Result) → ∀ c env ss ret, Check p c env ss ret

def checkCases (runStep : Runner p) (env : Env) (item acc : String) (ss : List IR.Step)
    (last : Expr) : List Case → Except String
      { pairs : List (Case × Trace) // ∀ pair ∈ pairs, ValidCase p env item acc ss last pair.1 pair.2 }
  | [] => pure ⟨[], by simp⟩
  | r :: rs => do
    let t ← runStep r.replies r.ctx ((acc, r.before) :: (item, r.row) :: env) ss last
    if t.val.events != r.events then throw "unexpected fold events"
    if eq : t.val.value = r.after then
      let rest ← checkCases runStep env item acc ss last rs
      return ⟨(r,t.val) :: rest.val, fun pair h => by
        rcases List.mem_cons.mp h with e | e
        · subst pair
          exact ⟨eq, t.property⟩
        · exact rest.property pair e⟩
    throw s!"unexpected fold transition {t.val.value.show}, expected {r.after.show}"

def walk (plans : List Plan) (loops : List Loop) : (replies : List (Call × Result)) → (fuel : Nat) → (c : Context) → (env : Env) →
    (ss : List IR.Step) → (ret : Expr) → Check p c env ss ret
  | _, 0, _, _, _, _ => .error "map depth"
  | _, n+1, c, env, [], ret => do
    let x ← expr p c n env ret
    return ⟨⟨x.val, [], fun _ _ calls => calls = []⟩, fun σ h _ _ eq => by
      subst_vars
      exact .nil (x.property σ h)⟩
  | replies, n+1, c, env, .bind name _ _ e :: rest, ret => do
    let x ← expr p c n env e
    let v ← walk plans loops replies n c ((name, x.val) :: env) rest ret
    return ⟨v.val, fun σ h a l ok => .bind (x.property σ h) (v.property σ h a l ok)⟩
  | replies, n+1, c, env, .select name _ _ subject arms :: rest, ret => do
    let x ← expr p c n env subject
    match hx : x.val with
    | .tag tag _ =>
      match ha : arms.find? (·.1 == tag) with
      | none => throw "missing map arm"
      | some arm =>
        let a ← walk plans loops replies n c env arm.2.1 arm.2.2
        let b ← walk plans loops replies n c ((name, a.val.value) :: env) rest ret
        return ⟨⟨b.val.value, a.val.events ++ b.val.events, join a.val.fits b.val.fits⟩,
          fun σ h replies calls ok => by
            obtain ⟨left, right, rfl, first, second⟩ := ok
            have ev := x.property σ h
            rw [hx, inst] at ev
            exact .select ev ha (a.property σ h replies left first) (b.property σ h replies right second)⟩
    | _ => throw "opaque map subject"
  | replies, n+1, c, env, .call contract op _ es :: rest, ret => do
    let vs ← args p c n env es
    let key : Call := ⟨contract, op, vs.val⟩
    let b ← walk plans loops replies n c env rest ret
    return ⟨⟨b.val.value, .call key :: b.val.events, fun σ a l =>
      ∃ tail, l = substCall σ key :: tail ∧ b.val.fits σ a tail⟩, fun σ h a l ok => by
        obtain ⟨tail, rfl, valid⟩ := ok
        exact .call (allArgs p (vs.property σ h)) (b.property σ h a tail valid)⟩
  | replies, n+1, c, env, .ask name _ _ contract op es :: rest, ret => do
    let vs ← args p c n env es
    let key : Call := ⟨contract, op, vs.val⟩
    let some value := (c.answer.toList ++ replies).lookup key | throw s!"missing answer for {contract}.{op}"
    let b ← walk plans loops replies n c ((name, value) :: env) rest ret
    return ⟨⟨b.val.value, .call key :: b.val.events, fun σ a l =>
      a.find? (·.call == (substCall σ key).answerKey) = some ⟨(substCall σ key).answerKey, inst σ value⟩ ∧
      ∃ tail, l = substCall σ key :: tail ∧ b.val.fits σ a tail⟩, fun σ h a l ok => by
        obtain ⟨reply, tail, rfl, valid⟩ := ok
        exact .ask (allArgs p (vs.property σ h)) reply (b.property σ h a tail valid)⟩
  | replies, n+1, c, env, .fold name _ _ collection item _ acc initial ss last :: rest, ret => do
    let xs ← expr p c n env collection
    let seed ← expr p c n env initial
    if let some loop := loops.find? (fun l => l.label == acc && l.source == xs.val && l.seed == seed.val) then
      let checked ← checkCases p (fun answers => walk plans loops answers n) env item acc ss last loop.rules
      let b ← walk plans loops replies n c ((name, loop.target) :: env) rest ret
      let fits : Requirement := fun σ a calls => ∃ rows, inst σ xs.val = .list rows ∧
        Chain p checked.val env (instEnv σ env) a rows (inst σ seed.val) calls (inst σ loop.target)
      return ⟨⟨b.val.value, .loop loop.label :: b.val.events, join fits b.val.fits⟩,
        fun σ h a l ok => by
          obtain ⟨left, right, rfl, ⟨rows, source, valid⟩, tail⟩ := ok
          have ev := xs.property σ h
          dsimp only at ev
          rw [source] at ev
          exact .fold ev rfl (seed.property σ h)
            (executeChain p env _ item acc ss last _ checked.property a rows _ left _ valid)
            (b.property σ h a right tail)⟩
    let some m := plans.find? (·.input == xs.val) | throw "no matching map plan"
    if inputs : xs.val = m.input ∧ seed.val = .list [] then
      let inner := localEnv m env item acc
      let yes ← walk plans loops replies n (context m true) inner ss last
      let no ← if g : m.guarded then walk plans loops replies n (context m false) inner ss last
        else pure (⟨yes.val, fun σ h => yes.property σ (by simpa [context, g] using h)⟩ :
          { t : Trace // Block p (context m false) inner ss last t })
      if yes.val.events != m.events || (m.guarded && !no.val.events.isEmpty) then
        throw "unexpected map events"
      if out : yes.val.value = .text (outName m) ∧ no.val.value = .text (outName m) then
        let b ← walk plans loops replies n c ((name, .text m.output) :: env) rest ret
        return ⟨⟨b.val.value, .loop m.output :: b.val.events,
          join (expansion p m env yes.val no.val) b.val.fits⟩, fun σ h a l ok => by
            obtain ⟨left, right, rfl, ⟨rows, source, target, rfl, valid⟩, tail⟩ := ok
            have ev := xs.property σ h
            have zero := seed.property σ h
            rw [inputs.1, source] at ev
            rw [inputs.2, inst, instList] at zero
            have loop := iterations p m env item acc ss last yes.val no.val
              (by intro hit _; cases hit; exact no.property; exact yes.property) out σ a rows valid []
            have next := b.property σ h a right tail
            simp only [instEnv, inst, target] at next
            exact .fold ev rfl zero loop next⟩
      throw "map must append once"
    throw "expected empty map seed"

def run (plans : List Plan) := walk p plans [] []

end Buttermilk.Maps
