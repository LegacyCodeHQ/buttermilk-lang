import Buttermilk.Estimate
import Buttermilk.Shift

/-! Bound the difference between a function's result and its input through
conditional branches (notebook: reference/verification). -/

namespace Buttermilk.Verification

/-- Bounds on the difference covering both branches, or why there are none. -/
private def cover : Estimate → Estimate → Estimate
  | .known a, .known b => .known ⟨min a.lo b.lo, max a.hi b.hi⟩
  | .overflow op rep, _ | _, .overflow op rep => .overflow op rep
  | _, _ => .unknown

/-- The difference covering every estimate in a list, such as one per match arm. -/
private def coverAll : List Estimate → Estimate
  | [] => .unknown
  | [e] => e
  | e :: rest => cover e (coverAll rest)

private theorem coverAll_mem : ∀ {es : List Estimate} {d : Bounds} {e : Estimate},
    coverAll es = .known d → e ∈ es → ∃ b, e = .known b ∧ d.lo ≤ b.lo ∧ b.hi ≤ d.hi
  | [], _, _, _, mem => by cases mem
  | [x], d, e, h, mem => by
    simp only [coverAll] at h
    rw [List.mem_singleton.mp mem]
    exact ⟨d, h, Int.le_refl _, Int.le_refl _⟩
  | x :: y :: rest, d, e, h, mem => by
    simp only [coverAll] at h
    cases hx : x <;> cases hr : coverAll (y :: rest) <;> rw [hx, hr] at h <;> simp [cover] at h
    rename_i a c
    subst h
    rcases List.mem_cons.mp mem with same | later
    · subst same
      exact ⟨a, hx, by dsimp; omega, by dsimp; omega⟩
    · obtain ⟨b, hb, lo, hi⟩ := coverAll_mem hr later
      exact ⟨b, hb, by dsimp; omega, by dsimp; omega⟩

/-- The difference at one returned value. An exact shift of the input gives one
difference. Otherwise the result's interval and the input's interval in this
branch bound it from both sides. -/
def leafDifference (file : File) (wide : Bool) (ty name : String) (s : Scope)
    (steps : List Step) (ret : Value) : Estimate :=
  match s.lookup name with
  | some (some xb) =>
    let interval : Estimate := match estimateBody file ty ret s steps with
      | .known b => .known ⟨b.lo - xb.hi, b.hi - xb.lo⟩
      | e => e
    match bodyShift file wide ty ret [(name, some 0)] steps with
    | some k =>
      if !wide || decide (longMin ≤ xb.lo + k ∧ xb.hi + k ≤ longMax) then .known ⟨k, k⟩
      else interval
    | none => interval
  | _ => .unknown

/-- Walk conditional branches, narrowing the input in each, down to the values
they return. -/
def relate (file : File) (wide : Bool) (ty name : String) (s : Scope) : Value → Estimate
  | .ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    let yesScope := refineBranch file s operandType op.op true left right
    let noScope := refineBranch file s operandType op.op false left right
    cover
      (match yesSteps.getD [] with
       | [] => relate file wide ty name yesScope yes
       | steps => leafDifference file wide ty name yesScope steps yes)
      (match noSteps.getD [] with
       | [] => relate file wide ty name noScope no
       | steps => leafDifference file wide ty name noScope steps no)
  | .matchValue _ _ arms _ =>
    coverAll (arms.attach.map fun ⟨arm, _⟩ =>
      match arm.steps.getD [] with
      | [] => relate file wide ty name s arm.result
      | steps => leafDifference file wide ty name s steps arm.result)
  | v => leafDifference file wide ty name s [] v
termination_by v => sizeOf v
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | have smaller := List.sizeOf_lt_of_mem ‹_ ∈ _›
      rename_i arm _ _
      cases arm
      simp_all
      omega

/-- A body with local steps is one leaf; a bare return value may branch. -/
def relateBody (file : File) (wide : Bool) (ty name : String) (s : Scope)
    (steps : List Step) (ret : Value) : Estimate :=
  match steps with
  | [] => relate file wide ty name s ret
  | steps => leafDifference file wide ty name s steps ret

theorem leafDifference_sound {withMatch wide : Bool} {file : File} {ty name : String} {s : Scope}
    {env : Env} {steps : List Step} {ret : Value} {d : Bounds} {x : Int} {r : Result}
    (hs : Models s env) (hx : env.lookup name = some (.number x)) (exact : wrapInteger wide x = x)
    (hd : leafDifference file wide ty name s steps ret = .known d)
    (he : SourceEvaluatesBody file withMatch env steps ret ty r) :
    ∃ y, r = .number y ∧ d.lo ≤ y - x ∧ y - x ≤ d.hi := by
  unfold leafDifference at hd
  cases hlook : s.lookup name with
  | none => simp [hlook] at hd
  | some entry =>
    cases entry with
    | none => simp [hlook] at hd
    | some xb =>
      have model := hs name
      simp only [hlook] at model
      obtain ⟨r', hr', x', hx', xlo, xhi⟩ := model
      rw [hx] at hr'
      cases hr'
      cases hx'
      simp only [hlook] at hd
      have interval : (match estimateBody file ty ret s steps with
          | .known b => Estimate.known ⟨b.lo - xb.hi, b.hi - xb.lo⟩
          | e => e) = .known d → ∃ y, r = .number y ∧ d.lo ≤ y - x ∧ y - x ≤ d.hi := by
        intro h
        cases hb : estimateBody file ty ret s steps with
        | known b =>
          rw [hb] at h
          cases h
          obtain ⟨y, rfl, lo, hi⟩ := estimateBody_sound hs hb he
          exact ⟨y, rfl, by dsimp; omega, by dsimp; omega⟩
        | unknown => rw [hb] at h; contradiction
        | overflow => rw [hb] at h; contradiction
      cases hk : bodyShift file wide ty ret [(name, some 0)] steps with
      | none => simp only [hk] at hd; exact interval hd
      | some k =>
        simp only [hk] at hd
        split at hd
        · rename_i fits
          cases hd
          have model : ShiftModels wide [(name, some 0)] env x := by
            intro n j found
            by_cases same : n = name
            · subst same
              simp at found
              subst found
              simpa [exact] using hx
            · have different : (n == name) = false := by simpa using same
              simp [List.lookup_cons, different] at found
          have hy := bodyShift_sound model hk he
          refine ⟨wrapInteger wide (x + k), hy, ?_⟩
          have fixed : wrapInteger wide (x + k) = x + k := by
            cases wide
            · rfl
            · have limits : longMin ≤ xb.lo + k ∧ xb.hi + k ≤ longMax := by
                simpa using fits
              exact wrapInteger_exact true _ (by simp; omega) (by simp; omega)
          rw [fixed]
          dsimp
          omega
        · exact interval hd

theorem relate_sound {withMatch wide : Bool} {file : File} {ty name : String} (v : Value) :
    ∀ {s : Scope} {env : Env} {d : Bounds} {x : Int} {r : Result},
      Models s env → env.lookup name = some (.number x) → wrapInteger wide x = x →
      relate file wide ty name s v = .known d →
      SourceEvaluates file withMatch env v ty r →
      ∃ y, r = .number y ∧ d.lo ≤ y - x ∧ y - x ≤ d.hi := by
  intro s env d x r hs hx exact hd he
  cases shape : v
  case ifValue op left right operandType yes no position =>
    rw [shape] at hd he
    obtain ⟨yesSteps, yesValue⟩ := yes
    obtain ⟨noSteps, noValue⟩ := no
    rw [relate] at hd
    cases he with
    | ifValue _ first second body =>
      dsimp only at hd body
      let yesScope := refineBranch file s operandType op.op true left right
      let noScope := refineBranch file s operandType op.op false left right
      have branch : ∀ (steps : Option (List Step)) (value : Value) (scope : Scope) (e : Estimate),
          sizeOf value < sizeOf v →
          Models scope env →
          (match steps.getD [] with
           | [] => relate file wide ty name scope value
           | st => leafDifference file wide ty name scope st value) = e →
          ∀ b, e = .known b →
          SourceEvaluatesBody file withMatch env (steps.getD []) value ty r →
          ∃ y, r = .number y ∧ b.lo ≤ y - x ∧ y - x ≤ b.hi := by
        intro steps value scope e smaller model he' b hb body'
        subst he'
        cases hst : steps.getD [] with
        | nil =>
          rw [hst] at hb body'
          cases body' with
          | ret evaluated => exact relate_sound value model hx exact hb evaluated
        | cons step rest =>
          rw [hst] at hb body'
          exact leafDifference_sound model hx exact hb body'
      cases yesBound : (match yesSteps.getD [] with
          | [] => relate file wide ty name yesScope yesValue
          | st => leafDifference file wide ty name yesScope st yesValue) <;>
        cases noBound : (match noSteps.getD [] with
          | [] => relate file wide ty name noScope noValue
          | st => leafDifference file wide ty name noScope st noValue) <;>
        simp only [yesScope, noScope] at yesBound noBound <;>
        rw [yesBound, noBound] at hd <;> try (simp [cover] at hd)
      rename_i yb nb
      split at body
      · rename_i taken
        have model := refineBranch_sound hs first second taken
        obtain ⟨y, hy, lo, hi⟩ := branch yesSteps yesValue yesScope _ (by rw [shape]; simp; omega) model yesBound yb rfl body
        subst hd
        exact ⟨y, hy, by dsimp; omega, by dsimp; omega⟩
      · rename_i skipped
        have model := refineBranch_sound hs first second (by simpa using skipped)
        obtain ⟨y, hy, lo, hi⟩ := branch noSteps noValue noScope _ (by rw [shape]; simp; omega) model noBound nb rfl body
        subst hd
        exact ⟨y, hy, by dsimp; omega, by dsimp; omega⟩
  case matchValue subject parts arms position =>
    rw [shape] at hd he
    rw [relate] at hd
    have arm_sound : ∀ arm, arm ∈ arms →
        SourceEvaluatesBody file withMatch env (arm.steps.getD []) arm.result ty r →
        ∃ y, r = .number y ∧ d.lo ≤ y - x ∧ y - x ≤ d.hi := by
      intro arm mem body
      have smaller : sizeOf arm.result < sizeOf v := by
        rw [shape]
        have := List.sizeOf_lt_of_mem mem
        cases arm
        simp_all
        omega
      obtain ⟨b, hb, dlo, dhi⟩ := coverAll_mem hd
        (List.mem_map.mpr ⟨⟨arm, mem⟩, List.mem_attach _ _, rfl⟩)
      dsimp only at hb
      cases hst : arm.steps.getD [] with
      | nil =>
        rw [hst] at hb body
        cases body with
        | ret evaluated =>
          obtain ⟨y, hy, lo, hi⟩ := relate_sound arm.result hs hx exact hb evaluated
          exact ⟨y, hy, by omega, by omega⟩
      | cons step rest =>
        rw [hst] at hb body
        obtain ⟨y, hy, lo, hi⟩ := leafDifference_sound hs hx exact hb body
        exact ⟨y, hy, by omega, by omega⟩
    cases he with
    | matchLocal _ _ selected body => exact arm_sound _ (List.mem_of_find?_eq_some selected) body
    | matchGlobal _ _ _ _ selected body => exact arm_sound _ (List.mem_of_find?_eq_some selected) body
  all_goals
    subst shape
    rw [relate.eq_def] at hd
    exact leafDifference_sound hs hx exact hd (.ret he)
termination_by sizeOf v
decreasing_by
  all_goals
    simp_wf
    first | assumption | omega

theorem relateBody_sound {withMatch wide : Bool} {file : File} {ty name : String} {s : Scope}
    {env : Env} {steps : List Step} {ret : Value} {d : Bounds} {x : Int} {r : Result}
    (hs : Models s env) (hx : env.lookup name = some (.number x)) (exact : wrapInteger wide x = x)
    (hd : relateBody file wide ty name s steps ret = .known d)
    (he : SourceEvaluatesBody file withMatch env steps ret ty r) :
    ∃ y, r = .number y ∧ d.lo ≤ y - x ∧ y - x ≤ d.hi := by
  unfold relateBody at hd
  cases steps with
  | nil =>
    cases he with
    | ret evaluated => exact relate_sound ret hs hx exact hd evaluated
  | cons step rest => exact leafDifference_sound hs hx exact hd he

end Buttermilk.Verification
