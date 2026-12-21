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

-- An unknown local binding still hides a top-level value.
private abbrev Sizes := List (String × Option Nat)

private def parameterSizes (params : List ParamDecl) : Sizes :=
  params.map fun p => (p.name.text, none)

private def literalSize : Value → Option Nat
  | .list items _ => some items.length
  | .range (.number start _) (.number upper _) _ => some (upper.toInt! - start.toInt!).toNat
  | _ => none

private def collectionSize (file : File) (sizes : Sizes) : Value → Option Nat
  | .path head [] =>
    match sizes.lookup head.text with
    | some size => size
    | none => (file.values.find? (·.name.text == head.text)).bind (literalSize ·.value)
  | value => literalSize value

private def SizeBound (result : Result) (size : Nat) : Prop :=
  ∀ cursor, ForCursor.ofResult result = some cursor → cursor.remaining ≤ size

private def ModelsSizes (sizes : Sizes) (env : Env) : Prop :=
  ∀ name, match sizes.lookup name with
  | none => env.lookup name = none
  | some none => True
  | some (some size) => ∃ value, env.lookup name = some value ∧ SizeBound value size

private theorem ModelsSizes.bind {sizes : Sizes} {env : Env} (model : ModelsSizes sizes env)
    (name : String) (value : Result) (size : Option Nat)
    (bounded : ∀ n, size = some n → SizeBound value n) :
    ModelsSizes ((name, size) :: sizes) ((name, value) :: env) := by
  intro key
  by_cases eq : key = name
  · subst key
    cases size with
    | none => simp
    | some n => simpa [List.lookup_cons] using bounded n rfl
  · have different : (key == name) = false := by simpa using eq
    simpa only [List.lookup_cons, different] using model key

private theorem ModelsSizes.unknown {sizes : Sizes} {env : Env} (model : ModelsSizes sizes env)
    (name : String) (value : Result) : ModelsSizes ((name, none) :: sizes) ((name, value) :: env) :=
  model.bind name value none (by intros; contradiction)

private theorem parameterSizes_sound (params : List ParamDecl) (args : List Result) :
    ModelsSizes (parameterSizes params) (bindParams params args) := by
  induction params generalizing args with
  | nil => simp [ModelsSizes, parameterSizes, bindParams]
  | cons p ps ih =>
    cases args with
    | nil =>
      intro name
      by_cases same : (name == p.name.text) = true
      · simp [parameterSizes, List.lookup_cons, same]
      · have different : (name == p.name.text) = false := by simpa using same
        simpa only [parameterSizes, List.map_cons, List.lookup_cons, different, bindParams] using
          ih [] name
    | cons arg rest =>
      exact (ih rest).unknown p.name.text arg

private theorem literalSize_sound {file answers depth env value ty calls result n}
    (bound : literalSize value = some n) (run : RunValue file answers depth env value ty calls result) :
    SizeBound result n := by
  cases run with
  | list values =>
    have length := values.resultLength
    simp at length
    simp only [literalSize, Option.some.injEq] at bound
    intro cursor h
    simp only [ForCursor.ofResult, Option.some.injEq] at h
    subst cursor
    simp [ForCursor.remaining, ← length, bound]
  | range _ ascending left right =>
    cases left <;> cases right <;> try contradiction <;> try (simp [literalSize] at bound; contradiction)
    rename_i start _ upper _
    simp only [literalSize, Option.some.injEq] at bound
    intro cursor h
    simp [rangeResult, ForCursor.ofResult, ascending] at h
    subst cursor
    simp [ForCursor.remaining, bound]
  | _ => contradiction

private theorem collectionSize_sound {file sizes env answers depth value ty calls result n}
    (model : ModelsSizes sizes env) (bound : collectionSize file sizes value = some n)
    (run : RunValue file answers depth env value ty calls result) : SizeBound result n := by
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
        | some size =>
          rw [localSize] at slot bound
          cases bound
          obtain ⟨_, lookup, sizeBound⟩ := slot
          cases read with
          | «local» h => rw [lookup] at h; cases h; exact sizeBound
          | «global» missing _ _ => simp [lookup] at missing
  | _ => exact literalSize_sound (by simpa only [collectionSize] using bound) run

private def add (a b : Option Nat) : Option Nat := do
  return (← a) + (← b)

private def largest (a b : Option Nat) : Option Nat := do
  return max (← a) (← b)

private def scale (size cost : Option Nat) : Option Nat := do
  return (← size) * (← cost)

private def sumBounds (bound : Value → Option Nat) (values : List Value) : Option Nat :=
  values.foldr (add ∘ bound) (some 0)

mutual
private def valueBound (file : File) (c : Counter) (sizes : Sizes) : Nat → Value → Option Nat
  | 0, _ => none
  | fuel + 1, value =>
    let bound := valueBound file c sizes fuel
    let args := sumBounds bound
    let branch := fun steps ret => bodyBound file c sizes fuel (steps.getD []) ret
    match value with
    | .number .. | .text .. | .path .. => some 0
    | .binary _ l r | .range l r _ | .listAppend l r _ _ => add (bound l) (bound r)
    | .convert _ v => bound v
    | .parts fs _ | .tag _ fs => args (fs.map Prod.snd)
    | .list vs _ | .call _ vs => args vs
    | .method recv _ vs _ => add (bound recv) (args vs)
    | .matchValue _ arms _ =>
      arms.foldr (fun arm rest => largest (branch arm.steps arm.result) rest) (some 0)
    | .ifValue _ l r _ yes no _ =>
      add (add (bound l) (bound r)) (largest (branch yes.steps yes.result) (branch no.steps no.result))
    | .forValue item collection _ accumulator initial body _ =>
      let loopSizes := (accumulator.text, none) :: (item.text, none) :: sizes
      let cost := bodyBound file c loopSizes fuel (body.steps.getD []) body.result
      add (add (bound collection) (bound initial)) (scale (collectionSize file sizes collection) cost)
termination_by fuel => fuel

private def bodyBound (file : File) (c : Counter) (sizes : Sizes) :
    Nat → List Step → Value → Option Nat
  | 0, _, _ => none
  | fuel + 1, [], ret => valueBound file c sizes fuel ret
  | fuel + 1, .bind name _ value :: steps, ret =>
    let more := (name.text, collectionSize file sizes value) :: sizes
    add (valueBound file c sizes fuel value) (bodyBound file c more fuel steps ret)
  | fuel + 1, .call platform op _ :: steps, ret =>
    add (some (c.hit platform.text op.text)) (bodyBound file c sizes fuel steps ret)
  | fuel + 1, .ask name _ platform op _ :: steps, ret =>
    add (some (c.hit platform.text op.text)) (bodyBound file c ((name.text, none) :: sizes) fuel steps ret)
termination_by fuel => fuel
end

private theorem add_some {a b : Option Nat} {n : Nat} (h : add a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = x + y := by
  cases a <;> cases b <;> simp_all [add]

private theorem largest_some {a b : Option Nat} {n : Nat} (h : largest a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = max x y := by
  cases a <;> cases b <;> simp_all [largest]

private theorem scale_some {a b : Option Nat} {n : Nat} (h : scale a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = x * y := by
  cases a <;> cases b <;> simp_all [scale]

private def Bounds (c : Counter) (bound : Option Nat) (calls : List Call) : Prop :=
  ∀ n, bound = some n → c.count calls ≤ n

private theorem Bounds.add {c : Counter} {a b : Option Nat} {first rest : List Call}
    (left : Bounds c a first) (right : Bounds c b rest) :
    Bounds c (add a b) (first ++ rest) := by
  intro n h
  obtain ⟨x, y, hx, hy, rfl⟩ := add_some h
  rw [c.count_append]
  exact Nat.add_le_add (left x hx) (right y hy)

private theorem bounds_nil (c : Counter) : Bounds c (some 0) [] := by
  intro n _
  exact Nat.zero_le n

private theorem args_bound {file answers depth env vs types calls results c bound}
    (run : RunArgs file answers depth env vs types calls results)
    (sound : ∀ v ∈ vs, ∀ {ty effects r}, RunValue file answers depth env v ty effects r →
      Bounds c (bound v) effects) :
    Bounds c (sumBounds bound vs) calls := by
  cases run with
  | nil => exact bounds_nil c
  | cons head tail =>
    exact (sound _ (by simp) head).add (args_bound tail (fun v hv => sound v (by simp [hv])))
termination_by vs.length

private theorem fields_bound {file answers depth env fs types calls results c bound}
    (run : RunFields file answers depth env fs types calls results)
    (sound : ∀ v ∈ fs.map Prod.snd, ∀ {ty effects r}, RunValue file answers depth env v ty effects r →
      Bounds c (bound v) effects) :
    Bounds c (sumBounds bound (fs.map Prod.snd)) calls := by
  cases run with
  | nil => exact bounds_nil c
  | cons head tail =>
    exact (sound _ (by simp) head).add (fields_bound tail (fun v hv => sound v (by simp [hv])))
termination_by fs.length

private theorem maxAmong {α : Type} {options : List α} {bound : α → Option Nat}
    {option : α} (member : option ∈ options)
    (total : options.foldr (largest ∘ bound) (some 0) = some n) :
    ∃ k, bound option = some k ∧ k ≤ n := by
  induction options generalizing n with
  | nil => contradiction
  | cons first tail ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := largest_some total
    rcases List.mem_cons.mp member with rfl | onTail
    · exact ⟨a, ha, Nat.le_max_left ..⟩
    · obtain ⟨k, hk, le⟩ := ih onTail hb
      exact ⟨k, hk, Nat.le_trans le (Nat.le_max_right ..)⟩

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
private theorem valueBound_sound (fuel : Nat) {file answers depth env sizes value ty calls result c}
    (model : ModelsSizes sizes env) (run : RunValue file answers depth env value ty calls result) :
    Bounds c (valueBound file c sizes fuel value) calls := by
  cases fuel with
  | zero => simp [Bounds, valueBound]
  | succ fuel =>
    cases run with
    | number | text | path | tagAlone => simpa only [valueBound] using bounds_nil c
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
      · exact Nat.le_trans (bodyBound_sound fuel model branch a ha) (Nat.le_max_left ..)
      · exact Nat.le_trans (bodyBound_sound fuel model branch b hb) (Nat.le_max_right ..)
    | forValue _ _ collection cursor initial loop =>
      simp only [valueBound]
      refine ((valueBound_sound fuel model collection).add (valueBound_sound fuel model initial)).add ?_
      intro n total
      obtain ⟨size, cost, sizeKnown, costKnown, rfl⟩ := scale_some total
      have fits := collectionSize_sound model sizeKnown collection _ cursor
      refine Nat.le_trans (loop_bound loop c cost ?_) (Nat.mul_le_mul_right cost fits)
      intro current value effects next iteration
      exact bodyBound_sound fuel ((model.unknown _ value).unknown _ current) iteration cost costKnown
termination_by fuel

private theorem bodyBound_sound (fuel : Nat) {file answers depth env sizes steps ret ty calls result c}
    (model : ModelsSizes sizes env) (run : RunBody file answers depth env steps ret ty calls result) :
    Bounds c (bodyBound file c sizes fuel steps ret) calls := by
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
      exact Nat.add_le_add_left (bodyBound_sound fuel model tail rest h) _
    | ask _ _ _ tail =>
      intro n total
      simp only [bodyBound] at total
      obtain ⟨_, rest, eq, h, rfl⟩ := add_some total
      cases eq
      exact Nat.add_le_add_left (bodyBound_sound fuel (model.unknown _ _) tail rest h) _
termination_by fuel
end

/-- An upper bound accepts only when the body's call count fits the claim. -/
def withinBound (file : File) (f : FnDecl) (c : Counter) : Bool :=
  match bodyBound file c (parameterSizes f.params) 256 f.steps f.returnValue with
  | some n => decide (n ≤ c.expected)
  | none => false

/-- Every completed invocation of an accepted body respects its call bound. -/
theorem withinBound_sound {file : File} {f : FnDecl} {c : Counter}
    (ok : withinBound file f c = true) {answers depth args calls r}
    (run : RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    c.count calls ≤ c.expected := by
  unfold withinBound at ok
  split at ok
  · rename_i n computed
    exact Nat.le_trans (bodyBound_sound 256 (parameterSizes_sound f.params args) run n computed)
      (of_decide_eq_true ok)
  · contradiction

end Buttermilk.Verification.Effects
