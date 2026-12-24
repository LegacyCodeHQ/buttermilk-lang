import Buttermilk.MatchRun

/-! Upper bounds for the number of calls in a completed source execution.
Sequence adds bounds, a decision takes their maximum, and a fold scales
the body's bound by the number of items it may visit. -/

namespace Buttermilk.Verification.Effects

open Source

structure Counter where
  platform : String
  operation : Option String
  expected : Nat

def Counter.hit (c : Counter) (p op : String) : Nat :=
  if c.platform == p && c.operation.all (· == op) then 1 else 0

def Counter.count (c : Counter) : List Call → Nat
  | [] => 0
  | x :: xs => c.hit x.contract x.operation + c.count xs

private theorem Counter.count_append (c : Counter) (a b : List Call) :
    c.count (a ++ b) = c.count a + c.count b := by
  induction a with
  | nil => simp [Counter.count]
  | cons x xs ih => simp [Counter.count, ih, Nat.add_assoc]

-- A conservative bound of fixed + perBudget × the input budget.
private structure Cost where
  fixed : Nat
  perBudget : Nat

private def Cost.constant (n : Nat) : Cost := ⟨n, 0⟩
private def Cost.budget : Cost := ⟨0, 1⟩

private def Cost.atBudget (c : Cost) (budget : Nat) : Nat :=
  c.fixed + c.perBudget * budget

private inductive SizeInfo where
  | unknown
  | budget
  | collection (bound : Cost)

-- An unknown local binding still hides a top-level value.
private abbrev Sizes := List (String × SizeInfo)

private def parameterSizes : List ParamDecl → Option String → Sizes
  | [], _ => []
  | p :: ps, budget =>
    if budget == some p.name.text then
      (p.name.text, .budget) :: parameterSizes ps none
    else (p.name.text, .unknown) :: parameterSizes ps budget

private def literalSize : Value → Option Cost
  | .list items _ => some (.constant items.length)
  | .range (.number start _) (.number upper _) _ =>
    some (.constant (upper.toInt! - start.toInt!).toNat)
  | _ => none

private def collectionSize (file : File) (sizes : Sizes) : Value → Option Cost
  | .path head [] =>
    match sizes.lookup head.text with
    | some (.collection size) => some size
    | some _ => none
    | none => (file.values.find? (·.name.text == head.text)).bind (literalSize ·.value)
  | .range (.number start _) (.path upper []) _ =>
    match sizes.lookup upper.text with
    | some .budget => if 0 ≤ start.toInt! then some .budget else none
    | _ => none
  | value => literalSize value

private def SizeBound (result : Result) (size : Nat) : Prop :=
  ∀ cursor, ForCursor.ofResult result = some cursor → cursor.remaining ≤ size

private def ModelsSizes (budget : Nat) (sizes : Sizes) (env : Env) : Prop :=
  ∀ name, match sizes.lookup name with
  | none => env.lookup name = none
  | some .unknown => True
  | some .budget => (∃ value, env.lookup name = some value) ∧
    ∀ n, env.lookup name = some (.number n) → n.toNat = budget
  | some (.collection size) =>
    ∃ value, env.lookup name = some value ∧ SizeBound value (size.atBudget budget)

private theorem ModelsSizes.push {budget sizes env} (model : ModelsSizes budget sizes env)
    (name : String) (value : Result) (info : SizeInfo)
    (sound : match info with
      | .unknown => True
      | .budget => ∀ n, value = .number n → n.toNat = budget
      | .collection size => SizeBound value (size.atBudget budget)) :
    ModelsSizes budget ((name, info) :: sizes) ((name, value) :: env) := by
  intro key
  by_cases eq : key = name
  · subst key
    cases info with
    | unknown => simp
    | budget =>
      simp only [List.lookup_cons, beq_self_eq_true]
      exact ⟨⟨value, rfl⟩, fun n eq => sound n (Option.some.inj eq)⟩
    | collection size => simpa [List.lookup_cons] using sound
  · have different : (key == name) = false := by simpa using eq
    simpa only [List.lookup_cons, different] using model key

private theorem ModelsSizes.bind {budget sizes env} (model : ModelsSizes budget sizes env)
    (name : String) (value : Result) (size : Option Cost)
    (bounded : ∀ n, size = some n → SizeBound value (n.atBudget budget)) :
    ModelsSizes budget ((name, (size.map SizeInfo.collection).getD .unknown) :: sizes) ((name, value) :: env) := by
  cases size with
  | none => exact model.push name value .unknown trivial
  | some n => exact model.push name value (.collection n) (bounded n rfl)

private theorem ModelsSizes.unknown {budget sizes env} (model : ModelsSizes budget sizes env)
    (name : String) (value : Result) : ModelsSizes budget ((name, .unknown) :: sizes) ((name, value) :: env) :=
  model.push name value .unknown trivial

private theorem parameterSizes_sound {file params args} (shapes : ShapeArgs file args params)
    (name : Option String) (budget : Nat)
    (known : ∀ key n, name = some key → (bindParams params args).lookup key = some (.number n) →
      n.toNat = budget) :
    ModelsSizes budget (parameterSizes params name) (bindParams params args) := by
  induction shapes generalizing name with
  | nil => simp [ModelsSizes, parameterSizes, bindParams]
  | @cons value rest p ps _ _ ih =>
    unfold parameterSizes
    by_cases first : name = some p.name.text
    · simp only [first, beq_self_eq_true, ite_true, bindParams]
      refine (ih none (by intros; contradiction)).push p.name.text value .budget ?_
      intro n eq
      exact known p.name.text n first (by simp [bindParams, eq])
    · have different : (name == some p.name.text) = false := by simpa using first
      simp only [different, bindParams]
      refine (ih name ?_).unknown p.name.text value
      intro key n selected read
      have other : (key == p.name.text) = false := by
        rw [selected] at first
        simpa using first
      exact known key n selected (by simp only [bindParams, List.lookup_cons, other]; exact read)

private theorem literalSize_sound {file answers depth env value ty calls result n budget}
    (bound : literalSize value = some n) (run : RunValue file answers depth env value ty calls result) :
    SizeBound result (n.atBudget budget) := by
  cases run with
  | list values =>
    have length := values.resultLength
    simp at length
    simp only [literalSize, Option.some.injEq] at bound
    intro cursor h
    simp only [ForCursor.ofResult, Option.some.injEq] at h
    subst cursor
    simp [ForCursor.remaining, ← length, ← bound, Cost.constant, Cost.atBudget]
  | range _ ascending left right =>
    cases left <;> cases right <;> try contradiction <;> try (simp [literalSize] at bound; contradiction)
    rename_i start _ upper _
    simp only [literalSize, Option.some.injEq] at bound
    intro cursor h
    simp [rangeResult, ForCursor.ofResult, ascending] at h
    subst cursor
    simp [ForCursor.remaining, ← bound, Cost.constant, Cost.atBudget]
  | _ => contradiction

private theorem readBudget {file answers depth env sizes h value budget}
    (model : ModelsSizes budget sizes env) (marked : sizes.lookup h.text = some .budget)
    (read : ReadName file answers depth env h (.number value)) : value.toNat = budget := by
  have slot := model h.text
  rw [marked] at slot
  cases read with
  | «local» found => exact slot.2 value found
  | «global» missing _ _ =>
    obtain ⟨_, found⟩ := slot.1
    simp [missing] at found

private theorem collectionSize_sound {file sizes env answers depth value ty calls result n budget}
    (model : ModelsSizes budget sizes env) (bound : collectionSize file sizes value = some n)
    (run : RunValue file answers depth env value ty calls result) : SizeBound result (n.atBudget budget) := by
  cases value with
  | path head parts =>
    cases parts with
    | cons => contradiction
    | nil =>
      cases run with
      | tagAlone _ => intro cursor h; contradiction
      | path _ read projection =>
        simp [Result.project] at projection
        subst result
        have slot := model head.text
        simp only [collectionSize] at bound
        cases localSize : sizes.lookup head.text with
        | none =>
          rw [localSize] at slot
          cases read with
          | «local» h => simp [slot] at h
          | «global» _ found evaluated =>
            rw [localSize, found] at bound
            exact literalSize_sound bound evaluated
        | some info =>
          rw [localSize] at slot bound
          cases info <;> try contradiction
          cases bound
          obtain ⟨_, lookup, sizeBound⟩ := slot
          cases read with
          | «local» h => rw [lookup] at h; cases h; exact sizeBound
          | «global» missing _ _ => simp [lookup] at missing
  | range lo hi pos =>
    cases lo <;> cases hi <;> try (exact literalSize_sound (by simpa only [collectionSize] using bound) run)
    rename_i start startPos upper parts
    cases parts with
    | cons => contradiction
    | nil =>
      simp only [collectionSize] at bound
      split at bound <;> try contradiction
      rename_i marked
      split at bound <;> try contradiction
      rename_i nonnegative
      cases bound
      cases run with
      | range _ ascending left right =>
        cases left
        cases right with
        | path _ read project =>
          simp [Result.project] at project
          subst_vars
          have known := readBudget model marked read
          intro cursor h
          simp [rangeResult, ForCursor.ofResult, ascending] at h
          subst cursor
          simp only [ForCursor.remaining, Cost.budget, Cost.atBudget, Nat.one_mul, Nat.zero_add]
          omega
  | _ => exact literalSize_sound (by simpa only [collectionSize] using bound) run

private def Cost.add (a b : Cost) : Cost :=
  ⟨a.fixed + b.fixed, a.perBudget + b.perBudget⟩

private def Cost.largest (a b : Cost) : Cost :=
  ⟨max a.fixed b.fixed, max a.perBudget b.perBudget⟩

private def Cost.scale (a b : Cost) : Option Cost :=
  if a.perBudget = 0 ∨ b.perBudget = 0 then
    some ⟨a.fixed * b.fixed, a.fixed * b.perBudget + a.perBudget * b.fixed⟩
  else none

private def add (a b : Option Cost) : Option Cost := do
  return (← a).add (← b)

private def largest (a b : Option Cost) : Option Cost := do
  return (← a).largest (← b)

private def scale (size cost : Option Cost) : Option Cost := do
  (← size).scale (← cost)

private def sumBounds (bound : Value → Option Cost) (values : List Value) : Option Cost :=
  values.foldr (add ∘ bound) (some (.constant 0))

mutual
private def valueBound (file : File) (c : Counter) (sizes : Sizes) : Nat → Value → Option Cost
  | 0, _ => none
  | fuel + 1, value =>
    let bound := valueBound file c sizes fuel
    let args := sumBounds bound
    let branch := fun steps ret => bodyBound file c sizes fuel (steps.getD []) ret
    match value with
    | .decimal .. | .number .. | .text .. | .path .. => some (.constant 0)
    | .binary _ l r | .range l r _ | .listAppend l r _ _ => add (bound l) (bound r)
    | .convert _ v => bound v
    | .parts fs _ | .tag _ fs => args (fs.map Prod.snd)
    | .list vs _ | .call _ vs => args vs
    | .method recv _ vs _ => add (bound recv) (args vs)
    | .matchCall .. => none -- Resolution removes a call subject before a checked function can run.
    | .matchValue _ _ arms _ =>
      arms.foldr (fun arm rest => largest (branch arm.steps arm.result) rest) (some (.constant 0))
    | .ifValue _ l r _ yes no _ =>
      add (add (bound l) (bound r)) (largest (branch yes.steps yes.result) (branch no.steps no.result))
    | .forValue item collection _ accumulator initial body _ =>
      let loopSizes := (accumulator.text, .unknown) :: (item.text, .unknown) :: sizes
      let cost := bodyBound file c loopSizes fuel (body.steps.getD []) body.result
      add (add (bound collection) (bound initial)) (scale (collectionSize file sizes collection) cost)
termination_by fuel => fuel

private def bodyBound (file : File) (c : Counter) (sizes : Sizes) :
    Nat → List Step → Value → Option Cost
  | 0, _, _ => none
  | fuel + 1, [], ret => valueBound file c sizes fuel ret
  | fuel + 1, .bind name _ value :: steps, ret =>
    let more := (name.text, ((collectionSize file sizes value).map SizeInfo.collection).getD .unknown) :: sizes
    add (valueBound file c sizes fuel value) (bodyBound file c more fuel steps ret)
  | fuel + 1, .call platform op _ :: steps, ret =>
    add (some (.constant (c.hit platform.text op.text))) (bodyBound file c sizes fuel steps ret)
  | fuel + 1, .ask name _ platform op _ :: steps, ret =>
    add (some (.constant (c.hit platform.text op.text))) (bodyBound file c ((name.text, .unknown) :: sizes) fuel steps ret)
termination_by fuel => fuel
end

private theorem Cost.add_at (a b : Cost) (budget : Nat) :
    (a.add b).atBudget budget = a.atBudget budget + b.atBudget budget := by
  simp only [Cost.add, Cost.atBudget, Nat.add_mul]
  omega

private theorem Cost.left_le (a b : Cost) (budget : Nat) :
    a.atBudget budget ≤ (a.largest b).atBudget budget :=
  Nat.add_le_add (Nat.le_max_left ..) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))

private theorem Cost.right_le (a b : Cost) (budget : Nat) :
    b.atBudget budget ≤ (a.largest b).atBudget budget :=
  Nat.add_le_add (Nat.le_max_right ..) (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

private theorem Cost.scale_at {a b result : Cost} (ok : a.scale b = some result) (budget : Nat) :
    result.atBudget budget = a.atBudget budget * b.atBudget budget := by
  unfold Cost.scale at ok
  split at ok <;> try contradiction
  rename_i zero
  cases ok
  rcases zero with ha | hb
  · simp [Cost.atBudget, ha, Nat.mul_add, Nat.mul_assoc]
  · simp [Cost.atBudget, hb, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm budget]

private theorem add_some {a b : Option Cost} {n : Cost} (h : add a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = x.add y := by
  cases a <;> cases b <;> simp_all [add]

private theorem largest_some {a b : Option Cost} {n : Cost} (h : largest a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = x.largest y := by
  cases a <;> cases b <;> simp_all [largest]

private theorem scale_some {a b : Option Cost} {n : Cost} (h : scale a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ x.scale y = some n := by
  cases a <;> cases b <;> simp_all [scale]

private def Bounds (c : Counter) (budget : Nat) (bound : Option Cost) (calls : List Call) : Prop :=
  ∀ n, bound = some n → c.count calls ≤ n.atBudget budget

private theorem Bounds.add {c : Counter} {budget} {a b : Option Cost} {first rest : List Call}
    (left : Bounds c budget a first) (right : Bounds c budget b rest) :
    Bounds c budget (add a b) (first ++ rest) := by
  intro n h
  obtain ⟨x, y, hx, hy, rfl⟩ := add_some h
  rw [c.count_append, Cost.add_at]
  exact Nat.add_le_add (left x hx) (right y hy)

private theorem bounds_nil (c : Counter) (budget : Nat) : Bounds c budget (some (.constant 0)) [] := by
  intro n _
  exact Nat.zero_le _

private theorem args_bound {file answers depth env vs types calls results c bound budget}
    (run : RunArgs file answers depth env vs types calls results)
    (sound : ∀ v ∈ vs, ∀ {ty effects r}, RunValue file answers depth env v ty effects r →
      Bounds c budget (bound v) effects) :
    Bounds c budget (sumBounds bound vs) calls := by
  cases run with
  | nil => exact bounds_nil c budget
  | cons head tail =>
    exact (sound _ (by simp) head).add (args_bound tail (fun v hv => sound v (by simp [hv])))
termination_by vs.length

private theorem fields_bound {file answers depth env fs types calls results c bound budget}
    (run : RunFields file answers depth env fs types calls results)
    (sound : ∀ v ∈ fs.map Prod.snd, ∀ {ty effects r}, RunValue file answers depth env v ty effects r →
      Bounds c budget (bound v) effects) :
    Bounds c budget (sumBounds bound (fs.map Prod.snd)) calls := by
  cases run with
  | nil => exact bounds_nil c budget
  | cons head tail =>
    exact (sound _ (by simp) head).add (fields_bound tail (fun v hv => sound v (by simp [hv])))
termination_by fs.length

private theorem maxAmong {α : Type} {options : List α} {bound : α → Option Cost}
    {option : α} {budget} (member : option ∈ options)
    (total : options.foldr (largest ∘ bound) (some (.constant 0)) = some n) :
    ∃ k, bound option = some k ∧ k.atBudget budget ≤ n.atBudget budget := by
  induction options generalizing n with
  | nil => contradiction
  | cons first tail ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := largest_some total
    rcases List.mem_cons.mp member with rfl | onTail
    · exact ⟨a, ha, Cost.left_le ..⟩
    · obtain ⟨k, hk, le⟩ := ih onTail hb
      exact ⟨k, hk, Nat.le_trans le (Cost.right_le ..)⟩

private theorem loop_bound {file answers depth env item acc body ty cursor state calls result}
    (run : RunFor file answers depth env item acc body ty cursor state calls result) (c : Counter) (n : Nat)
    (iteration : ∀ {current value effects next},
      RunBody file answers depth ((acc, current) :: (item, value) :: env)
        (body.steps.getD []) body.result ty effects next → c.count effects ≤ n) :
    c.count calls ≤ cursor.remaining * n := by
  suffices ∀ limit, cursor.remaining ≤ limit → c.count calls ≤ limit * n from this _ (Nat.le_refl _)
  intro limit fits
  induction limit generalizing cursor calls state result with
  | zero =>
    cases run with
    | done _ => exact Nat.zero_le _
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    cases run with
    | done _ => exact Nat.zero_le _
    | next advanced first more =>
      have smaller := ForCursor.advance_decreases advanced
      have tail := ih more (by omega)
      rw [c.count_append, Nat.succ_mul, Nat.add_comm (c.count _)]
      exact Nat.add_le_add tail (iteration first)

mutual
private theorem valueBound_sound (fuel : Nat) {file answers depth env sizes value ty calls result c budget}
    (model : ModelsSizes budget sizes env) (run : RunValue file answers depth env value ty calls result) :
    Bounds c budget (valueBound file c sizes fuel value) calls := by
  cases fuel with
  | zero => simp [Bounds, valueBound]
  | succ fuel =>
    cases run with
    | number | decimal | text | path | tagAlone => simpa only [valueBound] using bounds_nil c budget
    | parts fields | tag fields =>
      simp only [valueBound]
      exact fields_bound fields (fun _ _ {_ _ _} run => valueBound_sound fuel model run)
    | primitive _ _ left right _
    | unwrapped _ _ _ left right _
    | defined _ left right _
    | range _ _ left right
    | listAppend left right =>
      simp only [valueBound]
      exact (valueBound_sound fuel model left).add (valueBound_sound fuel model right)
    | convert _ _ inner _ =>
      simpa only [valueBound] using valueBound_sound fuel model inner (c := c)
    | list args | call _ args _ =>
      simp only [valueBound]
      exact args_bound args (fun _ _ {_ _ _} run => valueBound_sound fuel model run)
    | method _ _ recv args _ =>
      simp only [valueBound]
      exact (valueBound_sound fuel model recv).add
        (args_bound args (fun _ _ {_ _ _} run => valueBound_sound fuel model run))
    | matchValue _ selected branch =>
      intro n total
      simp only [valueBound] at total
      obtain ⟨k, hk, hle⟩ := maxAmong (List.mem_of_find?_eq_some selected) total
      exact Nat.le_trans (bodyBound_sound fuel model branch k hk) hle
    | ifValue left right branch =>
      simp only [valueBound]
      refine ((valueBound_sound fuel model left).add (valueBound_sound fuel model right)).add ?_
      intro n total
      obtain ⟨a, b, ha, hb, rfl⟩ := largest_some total
      split at branch
      · exact Nat.le_trans (bodyBound_sound fuel model branch a ha) (Cost.left_le ..)
      · exact Nat.le_trans (bodyBound_sound fuel model branch b hb) (Cost.right_le ..)
    | forValue _ _ collection cursor initial loop =>
      simp only [valueBound]
      refine ((valueBound_sound fuel model collection).add (valueBound_sound fuel model initial)).add ?_
      intro n total
      obtain ⟨size, cost, sizeKnown, costKnown, scaled⟩ := scale_some total
      have fits := collectionSize_sound model sizeKnown collection _ cursor
      rw [Cost.scale_at scaled]
      refine Nat.le_trans (loop_bound loop c (cost.atBudget budget) ?_) (Nat.mul_le_mul_right _ fits)
      intro current value effects next iteration
      exact bodyBound_sound fuel ((model.unknown _ value).unknown _ current) iteration cost costKnown
termination_by fuel

private theorem bodyBound_sound (fuel : Nat) {file answers depth env sizes steps ret ty calls result c budget}
    (model : ModelsSizes budget sizes env) (run : RunBody file answers depth env steps ret ty calls result) :
    Bounds c budget (bodyBound file c sizes fuel steps ret) calls := by
  cases fuel with
  | zero => simp [Bounds, bodyBound]
  | succ fuel =>
    cases run with
    | ret value => simpa only [bodyBound] using valueBound_sound fuel model value (c := c)
    | bind _ value tail =>
      simp only [bodyBound]
      exact (valueBound_sound fuel model value).add (bodyBound_sound fuel
        (model.bind _ _ _ (fun _ size => collectionSize_sound model size value)) tail)
    | call _ tail =>
      intro n total
      simp only [bodyBound] at total
      obtain ⟨_, rest, eq, h, rfl⟩ := add_some total
      cases eq
      rw [Cost.add_at]
      simp only [Cost.constant, Cost.atBudget, Nat.zero_mul, Nat.add_zero]
      exact Nat.add_le_add_left (bodyBound_sound fuel model tail rest h) _
    | ask _ _ _ tail =>
      intro n total
      simp only [bodyBound] at total
      obtain ⟨_, rest, eq, h, rfl⟩ := add_some total
      cases eq
      rw [Cost.add_at]
      simp only [Cost.constant, Cost.atBudget, Nat.zero_mul, Nat.add_zero]
      exact Nat.add_le_add_left (bodyBound_sound fuel (model.unknown _ _) tail rest h) _
termination_by fuel
end

private def certified (file : File) (f : FnDecl) (c : Counter) (parameter : Option String)
    (fixed perBudget : Nat) : Bool :=
  match bodyBound file c (parameterSizes f.params parameter) 256 f.steps f.returnValue with
  | some cost => decide (cost.fixed ≤ fixed ∧ cost.perBudget ≤ perBudget)
  | none => false

private theorem certified_sound {file : File} {f : FnDecl} {c : Counter} {parameter fixed perBudget}
    (ok : certified file f c parameter fixed perBudget = true) {answers depth args calls r budget}
    (model : ModelsSizes budget (parameterSizes f.params parameter) (bindParams f.params args))
    (run : RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    c.count calls ≤ fixed + perBudget * budget := by
  unfold certified at ok
  split at ok
  · rename_i computed found
    obtain ⟨fixedFits, factorFits⟩ := of_decide_eq_true ok
    exact Nat.le_trans (bodyBound_sound 256 model run computed found)
      (Nat.add_le_add fixedFits (Nat.mul_le_mul_right budget factorFits))
  · contradiction

/-- An upper bound accepts only when the body's call count fits the claim. -/
def withinBound (file : File) (f : FnDecl) (c : Counter) : Bool :=
  certified file f c none c.expected 0

/-- Every completed invocation of an accepted body respects its call bound. -/
theorem withinBound_sound {file : File} {f : FnDecl} {c : Counter}
    (ok : withinBound file f c = true) {answers depth args calls r}
    (shapes : ShapeArgs file args f.params)
    (run : RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    c.count calls ≤ c.expected := by
  have model := parameterSizes_sound shapes none 0 (by intros; contradiction)
  simpa using certified_sound ok model run

private def nonnegativeType (file : File) (type : String) : Bool :=
  match file.typeNamed? type with
  | some { body := .stored rep, limits := some (lower, _), .. } =>
    (rep.text == "int" || rep.text == "long") && decide (0 ≤ lower.text.toInt!)
  | _ => false

/-- The named budget must have a declared integer range with a nonnegative lower endpoint. -/
def budgetAllowed (file : File) (params : List ParamDecl) (name : String) : Bool :=
  ((params.find? (·.name.text == name)).map (fun p => nonnegativeType file p.type.text)).getD false

private theorem nonnegativeType_sound {file type value}
    (allowed : nonnegativeType file type = true) (shape : HasShape file value type) :
    ∃ n, value = .number n ∧ 0 ≤ n := by
  unfold nonnegativeType at allowed
  split at allowed <;> try contradiction
  rename_i _ _ representation lower upper named
  simp only [Bool.and_eq_true, decide_eq_true_eq] at allowed
  cases shape with
  | number h stored admits =>
    rw [named] at h
    cases h
    have declared := storedNumberAdmitted_declared admits
    simp [TypeDecl.admits] at declared
    exact ⟨_, rfl, Int.le_trans allowed.2 declared.1⟩
  | decimal h stored text | text h stored text =>
    rw [named] at h
    cases h
    cases stored
    simp [text] at allowed
  | parts h parts _ =>
    rw [named] at h
    cases h
    contradiction
  | tag h tags _ _ =>
    rw [named] at h
    cases h
    contradiction
  | range range _ _ _ => simp [File.rangeItem?, named] at range
  | list h list _ _ =>
    rw [named] at h
    cases h
    contradiction

theorem budgetAllowed_sound {file params args name}
    (allowed : budgetAllowed file params name = true) (shapes : ShapeArgs file args params) :
    ∃ n, (bindParams params args).lookup name = some (.number n) ∧ 0 ≤ n := by
  induction shapes with
  | nil => contradiction
  | @cons arg rest p ps shape _ ih =>
    unfold budgetAllowed at allowed
    rw [List.find?_cons] at allowed
    split at allowed
    · rename_i same
      obtain ⟨n, rfl, hn⟩ := nonnegativeType_sound allowed shape
      have sameName : (name == p.name.text) = true := beq_iff_eq.mpr (beq_iff_eq.mp same).symm
      exact ⟨n, by simp [bindParams, List.lookup_cons, sameName], hn⟩
    · rename_i different
      obtain ⟨n, lookup, hn⟩ := ih allowed
      have other : (name == p.name.text) = false :=
        beq_eq_false_iff_ne.mpr fun eq => (beq_eq_false_iff_ne.mp different) eq.symm
      exact ⟨n, by simpa only [bindParams, List.lookup_cons, other] using lookup, hn⟩

def withinBudget (file : File) (f : FnDecl) (c : Counter) (name : String) : Bool :=
  certified file f c (some name) 0 1

theorem withinBudget_sound {file : File} {f : FnDecl} {c : Counter} {name : String}
    (ok : withinBudget file f c name = true) {answers depth args calls r n}
    (shapes : ShapeArgs file args f.params)
    (read : (bindParams f.params args).lookup name = some (.number n))
    (run : RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    c.count calls ≤ n.toNat := by
  have model := parameterSizes_sound shapes (some name) n.toNat (by
    intro key value same found
    cases same
    rw [read] at found
    cases found
    rfl)
  simpa using certified_sound ok model run

end Buttermilk.Verification.Effects
