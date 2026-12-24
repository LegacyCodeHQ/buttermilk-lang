import Buttermilk.MatchLower

namespace Buttermilk.Symbolic
open IR

abbrev Env := List (String × Result)
abbrev Sub := String → Result

/- Text cells in templates are variables. The evaluator never admits text literals. -/
mutual
def inst (σ : Sub) : Result → Result
  | .text key => σ key
  | .parts fs => .parts (instEnv σ fs)
  | .tag tag fs => .tag tag (instEnv σ fs)
  | .list xs => .list (instList σ xs)
  | .decimal bits => .decimal bits
  | .number n => .number n

def instList (σ : Sub) : List Result → List Result
  | [] => []
  | v :: rest => inst σ v :: instList σ rest

def instEnv (σ : Sub) : Env → Env
  | [] => []
  | (k, v) :: rest => (k, inst σ v) :: instEnv σ rest
end

private theorem instList_map (σ : Sub) (xs : List Result) : instList σ xs = xs.map (inst σ) := by
  induction xs <;> simp [instList, *]

private theorem lookup {env : Env} {k : String} {r : Result}
    (h : env.lookup k = some r) (σ : Sub) : (instEnv σ env).lookup k = some (inst σ r) := by
  induction env with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨n, v⟩ := x
    by_cases eq : k = n
    · subst n; simp at h; simp [instEnv, h]
    · simp only [instEnv, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at h ⊢
      exact ih h

theorem bindInst (σ : Sub) (params : List (String × String)) (vs : List Result) :
    instEnv σ (bindNames params vs) = bindNames params (vs.map (inst σ)) := by
  induction params generalizing vs with
  | nil => simp [bindNames, instEnv]
  | cons x xs ih =>
    obtain ⟨n, t⟩ := x
    cases vs <;> simp [bindNames, instEnv, ih]

structure Context where
  given : List ((String × List Result) × Result) := []
  comparisons : List ((Op × Result × Result) × Bool) := []
  limit : Option (Int × Bool) := none
  timing : Option (Int × Bool) := none
  comparison : Option Bool := none
  append : Option (Result × Result × Result) := none
  extraAppends : List ((Result × Result) × Result) := []
  answer : Option (Call × Result) := none

@[simp] def Context.appendFor (c : Context) (xs x : Result) :=
  match c.extraAppends.lookup (xs,x) with
  | some out => some (xs,x,out)
  | none => c.append

def substCall (σ : Sub) (c : Call) : Call :=
  { c with arguments := c.arguments.map (inst σ) }

def answers (c : Context) (σ : Sub) : List Answer :=
  c.answer.toList.map fun (key, v) => ⟨(substCall σ key).answerKey, inst σ v⟩

def Premise (p : Program) (c : Context) (σ : Sub) : Prop :=
  (∀ (f : IR.Function) args v, c.given.lookup (f.name, args) = some v →
    p.functions.find? (·.name == f.name) = some f →
    EvalBodyIR p (bindNames f.params (args.map (inst σ))) f.steps f.returnValue (inst σ v)) ∧
  (∀ b, c.comparison = some b →
    Op.test .equal (σ "$key") (σ "#needle") = b) ∧
  (∀ d b, c.timing = some (d, b) →
    ∃ start clock : Int, σ "$start" = .number start ∧ σ "$clock" = .number clock ∧
      σ "#deadline" = .number (wrapInteger true (start + d)) ∧
      decide (wrapInteger true (start + d) ≤ clock) = b) ∧
  (∀ n b, c.limit = some (n, b) →
    ∃ a : Int, σ "$start" = .number a ∧ decide (a ≤ n) = b) ∧
  (∀ op x y b, c.comparisons.lookup (op, x, y) = some b →
    Op.test op (inst σ x) (inst σ y) = b) ∧
  (∀ xs x out, c.appendFor xs x = some (xs, x, out) →
    ∃ items, inst σ xs = .list items ∧ inst σ out = .list (appendItem items (inst σ x)))

abbrev Proven (p : Program) (c : Context) {α : Type} (P : Sub → α → Prop) :=
  Except String { v : α // ∀ σ, Premise p c σ → P σ v }

def Outcome (p : Program) (c : Context) (env : Env) (steps : List IR.Step) (ret : Expr)
    (σ : Sub) (out : List Call × Result) : Prop :=
  RunsBodyIR p (answers c σ) ret (instEnv σ env) steps (out.1.map (substCall σ)) (inst σ out.2) ∧
  (out.1 = [] → EvalBodyIR p (instEnv σ env) steps ret (inst σ out.2))

variable (p : Program) (c : Context)

theorem allArgs {env : Env} {es : List Expr} {vs : List Result}
    (h : EvalArgsIR p env es vs) : EvalAllIR p env es vs := by
  induction es generalizing vs with
  | nil => cases h; exact .nil
  | cons e es ih => cases h with | cons a b => exact .cons a (ih b)

mutual
def expr : (fuel : Nat) → (env : Env) → (e : Expr) →
    Proven p c (fun σ r => EvalIR p (instEnv σ env) e (inst σ r))
  | 0, _, _ => .error "expression depth"
  | fuel + 1, env, .ref kind n _ => do
    if h : kind = .value then
      match hm : p.values.find? (·.name == n) with
      | none => throw s!"unknown global {n}"
      | some g =>
        let v ← expr fuel [] g.value
        return ⟨v.val, fun σ premise => by
          subst kind
          exact .value hm (v.property σ premise)⟩
    else
      match hm : env.lookup n with
      | none => throw s!"unknown local {n}"
      | some v => return ⟨v, fun σ _ => .scoped h (lookup hm σ)⟩
  | fuel + 1, env, .parts _ fs => do
    let v ← fields fuel env fs
    return ⟨.parts v.val, fun σ h => by exact .parts (v.property σ h)⟩
  | fuel + 1, env, .tag _ t fs => do
    let v ← fields fuel env fs
    return ⟨.tag t v.val, fun σ h => by exact .tag (v.property σ h)⟩
  | _ + 1, _, .number n _ => return ⟨.number n, fun _ _ => .number⟩
  | fuel + 1, env, .list _ es => do
    let vs ← args fuel env es
    return ⟨.list vs.val, fun σ h => by dsimp only; rw [inst, instList_map]; exact .list (vs.property σ h)⟩
  | fuel + 1, env, .call ty .plus .primitive left right => do
    let x ← expr fuel env left
    let y ← expr fuel env right
    let some (d, b) := c.timing | throw "expected a deadline"
    if ok : c.timing = some (d, b) ∧ p.isLong ty = true ∧
        x.val = .text "$start" ∧ y.val = .number d then
      return ⟨.text "#deadline", fun σ h => by
        obtain ⟨a, _, ha, _, hs, _⟩ := h.2.2.1 d b ok.1
        have l := x.property σ h
        have r := y.property σ h
        rw [ok.2.2.1, inst, ha] at l
        rw [ok.2.2.2, inst] at r
        rw [inst, hs, ← ok.2.1]
        exact .primitive l r rfl⟩
    throw "wrong deadline sum"
  | fuel + 1, env, .comparison .less left right => do
    let x ← expr fuel env left
    let y ← expr fuel env right
    match hc : c.comparisons.lookup (.less, x.val, y.val) with
    | none => throw "missing strict comparison"
    | some b =>
      return ⟨.tag (if b then "holds" else "fails") [], fun σ h => by
        have ev := EvalIR.comparison (operator := .less) (x.property σ h) (y.property σ h)
        rw [conditionTag, h.2.2.2.2.1 _ _ _ _ hc] at ev
        exact ev⟩
  | fuel + 1, env, .comparison .lessEqual left right => do
    let x ← expr fuel env left
    let y ← expr fuel env right
    match hc : c.comparisons.lookup (.lessEqual, x.val, y.val) with
    | some b =>
      return ⟨.tag (if b then "holds" else "fails") [], fun σ h => by
        have ev := EvalIR.comparison (operator := .lessEqual) (x.property σ h) (y.property σ h)
        rw [conditionTag, h.2.2.2.2.1 _ _ _ _ hc] at ev
        exact ev⟩
    | none => pure ()
    if let some (n, pass) := c.limit then
      if ok : c.limit = some (n, pass) ∧ x.val = .text "$start" ∧ y.val = .number n then
        return ⟨.tag (if pass then "holds" else "fails") [], fun σ h => by
          obtain ⟨a, ha, hb⟩ := h.2.2.2.1 n pass ok.1
          have ev := EvalIR.comparison (operator := .lessEqual) (x.property σ h) (y.property σ h)
          rw [ok.2.1, ok.2.2, inst, inst, ha, conditionTag, Op.test, hb] at ev
          exact ev⟩
    let some (d, b) := c.timing | throw "expected a deadline comparison"
    if ok : c.timing = some (d, b) ∧ x.val = .text "#deadline" ∧ y.val = .text "$clock" then
      return ⟨.tag (if b then "holds" else "fails") [], fun σ h => by
        obtain ⟨a, t, _, ht, hs, hb⟩ := h.2.2.1 d b ok.1
        have ev := EvalIR.comparison (operator := .lessEqual) (x.property σ h) (y.property σ h)
        rw [ok.2.1, ok.2.2, inst, inst, hs, ht, conditionTag, Op.test, hb] at ev
        exact ev⟩
    throw "wrong deadline comparison"
  | fuel + 1, env, .comparison .equal left right => do
    let x ← expr fuel env left
    let y ← expr fuel env right
    match hc : c.comparisons.lookup (.equal, x.val, y.val) with
    | some b =>
      return ⟨.tag (if b then "holds" else "fails") [], fun σ h => by
        have ev := EvalIR.comparison (operator := .equal) (x.property σ h) (y.property σ h)
        rw [conditionTag, h.2.2.2.2.1 _ _ _ _ hc] at ev
        exact ev⟩
    | none => pure ()
    match hc : c.comparison with
    | none => throw "unsupported comparison"
    | some b =>
      if same : x.val = .text "$key" ∧ y.val = .text "#needle" then
        return ⟨.tag (if b then "holds" else "fails") [], fun σ h => by
          have ev := EvalIR.comparison (operator := .equal) (x.property σ h) (y.property σ h)
          rw [same.1, same.2, conditionTag, inst, inst, h.2.1 b hc] at ev
          exact ev⟩
      throw "wrong comparison operands"
  | fuel + 1, env, .listAppend _ receiver item => do
    let xs ← expr fuel env receiver
    let x ← expr fuel env item
    if let some (_, _, out) := c.appendFor xs.val x.val then
      if eq : c.appendFor xs.val x.val = some (xs.val, x.val, out) then
        return ⟨out, fun σ h => by
          obtain ⟨items, before, after⟩ := h.2.2.2.2.2 _ _ _ eq
          have list := xs.property σ h
          dsimp only at list ⊢
          rw [before] at list
          rw [after]
          exact .listAppend list (x.property σ h)⟩
    throw "unexpected append"
  | fuel + 1, env, .part base name _ => do
    let v ← expr fuel env base
    match hv : v.val with
    | .parts fs =>
      match hm : fs.lookup name with
      | none => throw s!"unknown field {name}"
      | some x => return ⟨x, fun σ h => by
          have ev := v.property σ h
          rw [hv, inst] at ev
          exact .part ev (lookup hm σ)⟩
    | .tag _ fs =>
      match hm : fs.lookup name with
      | none => throw s!"unknown field {name}"
      | some x => return ⟨x, fun σ h => by
          have ev := v.property σ h
          rw [hv, inst] at ev
          exact .choicePart ev (lookup hm σ)⟩
    | _ => throw s!"opaque projection {name}"
  | fuel + 1, env, .apply fn es _ => do
    let vs ← args fuel env es
    match hf : p.functions.find? (·.name == fn) with
    | none => throw s!"unknown function {fn}"
    | some f =>
      match hg : c.given.lookup (f.name, vs.val) with
      | some r =>
          return ⟨r, fun σ h => by
            have eq : f.name = fn := by simpa using List.find?_some hf
            exact .apply hf (vs.property σ h) (h.1 f _ _ hg (by simpa [eq] using hf))⟩
      | none => pure ()
      let v ← body fuel (bindNames f.params vs.val) f.steps f.returnValue
      if empty : v.val.1 = [] then
        return ⟨v.val.2, fun σ h => by
          have ev := (v.property σ h).2 empty
          rw [bindInst] at ev
          exact .apply hf (vs.property σ h) ev⟩
      throw "effect in pure function"
  | _ + 1, _, _ => .error "unsupported symbolic expression"

def fields : (fuel : Nat) → (env : Env) → (fs : List (String × Expr)) →
    Proven p c (fun σ rs => EvalFieldsIR p (instEnv σ env) fs (instEnv σ rs))
  | 0, _, _ => .error "fields depth"
  | _ + 1, _, [] => return ⟨[], fun _ _ => .nil⟩
  | fuel + 1, env, (name, e) :: rest => do
    let x ← expr fuel env e
    let xs ← fields fuel env rest
    return ⟨(name, x.val) :: xs.val, fun σ h => .cons (x.property σ h) (xs.property σ h)⟩

def args : (fuel : Nat) → (env : Env) → (es : List Expr) →
    Proven p c (fun σ (rs : List Result) => EvalArgsIR p (instEnv σ env) es (rs.map (inst σ)))
  | 0, _, _ => .error "arguments depth"
  | _ + 1, _, [] => return ⟨[], fun _ _ => .nil⟩
  | fuel + 1, env, e :: rest => do
    let x ← expr fuel env e
    let xs ← args fuel env rest
    return ⟨x.val :: xs.val, fun σ h => .cons (x.property σ h) (xs.property σ h)⟩

def body : (fuel : Nat) → (env : Env) → (steps : List IR.Step) → (ret : Expr) →
    Proven p c (Outcome p c env steps ret)
  | 0, _, _, _ => .error "body depth"
  | fuel + 1, env, [], ret => do
    let x ← expr fuel env ret
    return ⟨([], x.val), fun σ h => ⟨.nil (x.property σ h), fun _ => .ret (x.property σ h)⟩⟩
  | fuel + 1, env, .bind n _ _ e :: rest, ret => do
    let x ← expr fuel env e
    let v ← body fuel ((n, x.val) :: env) rest ret
    return ⟨v.val, fun σ h => ⟨.bind (x.property σ h) (v.property σ h).1,
      fun empty => .bind (x.property σ h) ((v.property σ h).2 empty)⟩⟩
  | fuel + 1, env, .select n _ _ subject arms :: rest, ret => do
    let s ← expr fuel env subject
    match hs : s.val with
    | .tag tag _ =>
      match ha : arms.find? (·.1 == tag) with
      | none => throw s!"no arm for {tag}"
      | some arm =>
        let a ← body fuel env arm.2.1 arm.2.2
        let b ← body fuel ((n, a.val.2) :: env) rest ret
        return ⟨(a.val.1 ++ b.val.1, b.val.2), fun σ h => by
          have ev := s.property σ h
          rw [hs, inst] at ev
          constructor
          · simp only [List.map_append]
            exact .select ev ha (a.property σ h).1 (b.property σ h).1
          · intro empty
            obtain ⟨l, r⟩ := List.append_eq_nil_iff.mp empty
            exact .select ev ha ((a.property σ h).2 l) ((b.property σ h).2 r)⟩
    | _ => throw "opaque match subject"
  | fuel + 1, env, .ask name _ _ contract op es :: rest, ret => do
    let vs ← args fuel env es
    let key : Call := ⟨contract, op, vs.val⟩
    match hc : c.answer with
    | none => throw "missing symbolic answer"
    | some (expected, r) =>
      if eq : expected = key then
        let v ← body fuel ((name, r) :: env) rest ret
        return ⟨(key :: v.val.1, v.val.2), fun σ h => by
          constructor
          · apply RunsBodyIR.ask (allArgs p (vs.property σ h)) _ (v.property σ h).1
            simp [answers, hc, eq, key, substCall, Call.answerKey]
          · simp⟩
      throw "unexpected platform arguments"
  | _ + 1, _, _, _ => .error "unsupported symbolic step"
end
end Buttermilk.Symbolic

namespace Buttermilk.Symbolic
open IR

/-- The exact entry, its symbolic arguments, observed calls and result. -/
def Equation (p : Program) (c : Context) (name : String) (inputs : List Result)
    (expected : Result) : Prop :=
  ∃ f, p.functions.find? (·.name == name) = some f ∧
    ∀ σ, Premise p c σ →
      RunsBodyIR p (answers c σ) f.returnValue (bindNames f.params (inputs.map (inst σ)))
        f.steps (c.answer.toList.map fun a => substCall σ a.1) (inst σ expected)

def certify (p : Program) (c : Context) (name : String) (inputs : List Result)
    (expected : Result) : Except String { _unit : Unit // Equation p c name inputs expected } := do
  match hf : p.functions.find? (·.name == name) with
  | none => throw s!"unknown function {name}"
  | some f =>
    if inputs.length != f.params.length then throw s!"wrong argument count for {name}"
    let v ← body p c 256 (bindNames f.params inputs) f.steps f.returnValue
    if result : v.val.2 = expected then
      if trace : v.val.1 = c.answer.toList.map Prod.fst then
        return ⟨(), f, hf, fun σ h => by
          have actual := (v.property σ h).1
          rw [bindInst, result, trace] at actual
          simpa [answers, List.map_map, Function.comp_def] using actual⟩
      throw "unexpected platform trace"
    throw s!"expected {expected.show}, got {v.val.2.show}"

end Buttermilk.Symbolic

namespace Buttermilk.Symbolic

/-- Both paths together give the exact result for any pair of clock readings. -/
def deadline (p : IR.Program) (name : String) (args : List Result) (delay : Int)
    (yes no : Result) : Except String { _u : Unit //
      ∀ (start clock : Int) (σ : Sub), σ "$start" = .number start → σ "$clock" = .number clock →
      σ "#deadline" = .number (wrapInteger true (start + delay)) →
      ∃ f, p.functions.find? (·.name == name) = some f ∧
        IR.RunsBodyIR p [] f.returnValue (IR.bindNames f.params (args.map (inst σ))) f.steps []
          (inst σ (if wrapInteger true (start + delay) ≤ clock then yes else no)) } := do
  let hit ← certify p { timing := some (delay, true) } name args yes
  let miss ← certify p { timing := some (delay, false) } name args no
  return ⟨(), by
    intro start clock σ hs hc hd
    split
    · rename_i h
      obtain ⟨f, hf, run⟩ := hit.property
      exact ⟨f, hf, run σ (by simp [Premise, hs, hc, hd, h])⟩
    · rename_i h
      obtain ⟨f, hf, run⟩ := miss.property
      exact ⟨f, hf, run σ (by simp [Premise, hs, hc, hd, Int.lt_of_not_ge h])⟩⟩
end Buttermilk.Symbolic
