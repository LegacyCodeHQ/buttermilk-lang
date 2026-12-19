import Buttermilk.BranchBounds

namespace Buttermilk.Verification

/-- A failed proof distinguishes unsupported expressions from possible overflow. -/
inductive Estimate where
  | known (bounds : Bounds)
  | unknown
  | overflow (operator : OpSym) (representation : String)

/-- An in-range result is unchanged by the target's integer representation. -/
theorem wrapInteger_exact (wide : Bool) (value : Int)
    (lo : (if wide then longMin else intMin) ≤ value)
    (hi : value ≤ (if wide then longMax else intMax)) :
    wrapInteger wide value = value := by
  cases wide
  · rfl
  · simp only [Bool.true_eq, ↓reduceIte, longMin, longMax] at lo hi
    exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-- Use the extremal operand combinations for the mathematical sum or difference.
An overflow at any step prevents using the range in a proof. -/
def arithmeticBounds (op : OpSym) (wide : Bool) : Estimate → Estimate → Estimate
  | .known a, .known b =>
    let result : Bounds := if op.op == .plus then ⟨a.lo + b.lo, a.hi + b.hi⟩ else ⟨a.lo - b.hi, a.hi - b.lo⟩
    if (if wide then longMin else intMin) ≤ result.lo ∧ result.hi ≤ (if wide then longMax else intMax) then
      .known result
    else .overflow op (if wide then "long" else "int")
  | .overflow op rep, _ | _, .overflow op rep => .overflow op rep
  | _, _ => .unknown

theorem arithmeticBounds_sound {a b bounds : Bounds} {x y : Int} {op : OpSym} {wide : Bool}
    (kind : op.op = .plus ∨ op.op = .minus)
    (h : arithmeticBounds op wide (.known a) (.known b) = .known bounds)
    (hx : a.contains (.number x)) (hy : b.contains (.number y)) :
    bounds.contains (.number (op.op.arithmetic wide x y)) := by
  rcases kind with hkind | hkind
  · by_cases fit : (if wide then longMin else intMin) ≤ a.lo + b.lo ∧
        a.hi + b.hi ≤ (if wide then longMax else intMax)
    · simp [arithmeticBounds, hkind, fit] at h
      subst bounds
      simp [Bounds.contains] at hx hy
      rw [show op.op = .plus from hkind]
      simp only [Op.arithmetic]
      rw [wrapInteger_exact wide _ (by omega) (by omega)]
      simp [Bounds.contains]
      omega
    · simp [arithmeticBounds, hkind, fit] at h
  · by_cases fit : (if wide then longMin else intMin) ≤ a.lo - b.hi ∧
        a.hi - b.lo ≤ (if wide then longMax else intMax)
    · simp [arithmeticBounds, hkind, fit] at h
      subst bounds
      simp [Bounds.contains] at hx hy
      rw [show op.op = .minus from hkind]
      simp only [Op.arithmetic]
      rw [wrapInteger_exact wide _ (by omega) (by omega)]
      simp [Bounds.contains]
      omega
    · simp [arithmeticBounds, hkind, fit] at h

/-- The interval containing both arm results, or the reason a bound is missing. -/
private def hull : Estimate → Estimate → Estimate
  | .known a, .known b => .known ⟨min a.lo b.lo, max a.hi b.hi⟩
  | .overflow op rep, _ | _, .overflow op rep => .overflow op rep
  | _, _ => .unknown

private theorem hull_contains {a b : Estimate} {bound : Bounds} {r : Result}
    (h : hull a b = .known bound)
    (either : (∃ x, a = .known x ∧ x.contains r) ∨ ∃ x, b = .known x ∧ x.contains r) :
    bound.contains r := by
  cases a <;> cases b <;> try contradiction
  simp only [hull, Estimate.known.injEq] at h
  subst bound
  rcases either with ⟨x, hx, hc⟩ | ⟨x, hx, hc⟩ <;> cases hx
  all_goals
    obtain ⟨n, rfl, hlo, hhi⟩ := hc
    exact ⟨n, rfl, by dsimp; omega, by dsimp; omega⟩

private theorem defaultStepsSize (steps : Option (List Step)) :
    sizeOf (steps.getD []) ≤ sizeOf steps := by
  cases steps <;> simp

mutual
/-- The fragment tracks literal and alias bounds, subtraction, and match results.
A match's interval covers every arm, including arms that might be unreachable. -/
def estimate (file : File) (s : Scope) (ty : String) : Value → Estimate
  | .binary op a b =>
    if (op.op == .plus || op.op == .minus) && (file.definedOp? ty op.op).isNone then
      arithmeticBounds op (file.isLong ty) (estimate file s ty a) (estimate file s ty b)
    else .unknown
  | .forValue .. => .unknown
  | .matchValue _ arms _ => estimateArms file s ty arms
  | .ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    hull
      (estimateBody file ty yes (refineBranch file s operandType op.op true left right) (yesSteps.getD []))
      (estimateBody file ty no (refineBranch file s operandType op.op false left right) (noSteps.getD []))
  | v => match atom file s file.values.length v ty with
    | some b => .known b
    | none => .unknown
termination_by value => sizeOf value
decreasing_by
  all_goals
    simp_wf
    first | omega | have smaller := defaultStepsSize yesSteps; omega
                | have smaller := defaultStepsSize noSteps; omega

private def estimateArms (file : File) (s : Scope) (ty : String) : List (MatchArm Value) → Estimate
  | [] => .unknown
  | [⟨_, steps, ret⟩] => estimateBody file ty ret s (steps.getD [])
  | ⟨_, steps, ret⟩ :: arm :: rest =>
    hull (estimateBody file ty ret s (steps.getD [])) (estimateArms file s ty (arm :: rest))
termination_by arms => sizeOf arms
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | have smaller := defaultStepsSize steps
      omega

/-- Each local of a pure body has the bounds of its initializer. -/
def estimateBody (file : File) (ty : String) (ret : Value) : Scope → List Step → Estimate
  | s, [] => estimate file s ty ret
  | s, .bind n t v :: rest =>
    match estimate file s t.text v with
    | .known b => estimateBody file ty ret ((n.text, some b) :: s) rest
    | .overflow op rep => .overflow op rep
    | .unknown => .unknown
  | _, _ => .unknown
termination_by _ steps => sizeOf ret + sizeOf steps
end

mutual
/-- An expression evaluated in a represented environment stays in its bounds. -/
theorem estimate_sound {file : File} {s : Scope} {env : Env} (hs : Models s env)
    {withMatch : Bool} {ty : String} (v : Value) {b : Bounds} {r : Result}
    (hb : estimate file s ty v = .known b) (he : SourceEvaluates file withMatch env v ty r) :
    b.contains r := by
  cases shape : v <;> rw [shape] at hb he <;> try simp only [estimate] at hb
  all_goals try
    split at hb
    · cases hb
      exact atom_sound hs file.values.length (by assumption) he
    · contradiction
  case forValue => contradiction
  case ifValue op left right operandType yes no position =>
    obtain ⟨yesSteps, yesValue⟩ := yes
    obtain ⟨noSteps, noValue⟩ := no
    cases he with
    | ifValue _ first second body =>
      simp only [estimate] at hb
      dsimp only at body
      let yesScope := refineBranch file s operandType op.op true left right
      let noScope := refineBranch file s operandType op.op false left right
      change hull (estimateBody file ty yesValue yesScope (yesSteps.getD []))
        (estimateBody file ty noValue noScope (noSteps.getD [])) = .known b at hb
      cases yesBound : estimateBody file ty yesValue yesScope (yesSteps.getD []) <;>
        cases noBound : estimateBody file ty noValue noScope (noSteps.getD []) <;>
        rw [yesBound, noBound] at hb <;> try contradiction
      split at body
      · rename_i taken
        have model := refineBranch_sound hs first second taken
        exact hull_contains hb (.inl ⟨_, rfl, estimateBody_sound model yesBound body⟩)
      · rename_i skipped
        have model := refineBranch_sound hs first second (by simpa using skipped)
        exact hull_contains hb (.inr ⟨_, rfl, estimateBody_sound model noBound body⟩)
  case matchValue subject arms position =>
    cases he with
    | matchLocal _ _ selected body | matchGlobal _ _ _ _ selected body =>
      exact estimateArms_sound hs (List.mem_of_find?_eq_some selected) hb body
  case binary op left right =>
    split at hb <;> try contradiction
    rename_i hop
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hop
    cases hl : estimate file s ty left <;> cases hr : estimate file s ty right <;>
      rw [hl, hr] at hb <;> try contradiction
    cases he with
    | defined hd _ _ _ => rw [hop.2] at hd; contradiction
    | primitive _ _ ha hc =>
      exact arithmeticBounds_sound hop.1 hb (estimate_sound hs left hl ha) (estimate_sound hs right hr hc)
termination_by sizeOf v
decreasing_by
  all_goals
    simp_wf
    first
    | rw [shape]
      simp_wf
      have yesSize := defaultStepsSize yesSteps
      have noSize := defaultStepsSize noSteps
      omega
    | subst v
      simp_wf
      omega

private theorem estimateArms_sound {file : File} {s : Scope} {env : Env} {withMatch : Bool}
    {ty : String} {b : Bounds} {r : Result} (hs : Models s env) :
    ∀ {arms : List (MatchArm Value)} {arm : MatchArm Value}, arm ∈ arms →
      estimateArms file s ty arms = .known b →
      SourceEvaluatesBody file withMatch env (arm.steps.getD []) arm.result ty r → b.contains r
  | [], _, mem, _, _ => by contradiction
  | [⟨_, steps, ret⟩], _, mem, hb, he => by
    have same := List.mem_singleton.mp mem
    subst same
    exact estimateBody_sound hs (by simpa only [estimateArms] using hb) he
  | ⟨_, steps, ret⟩ :: head :: rest, _, mem, hb, he => by
    simp only [estimateArms] at hb
    rcases List.mem_cons.mp mem with same | later
    · subst same
      cases left : estimateBody file ty ret s (steps.getD []) with
      | known bound =>
        rw [left] at hb
        exact hull_contains hb (.inl ⟨bound, rfl, estimateBody_sound hs left he⟩)
      | unknown | overflow =>
        rw [left] at hb
        cases other : estimateArms file s ty (head :: rest) <;> simp [hull, other] at hb
    · cases right : estimateArms file s ty (head :: rest) with
      | known bound =>
        rw [right] at hb
        exact hull_contains hb (.inr ⟨bound, rfl, estimateArms_sound hs later right he⟩)
      | unknown | overflow =>
        rw [right] at hb
        cases other : estimateBody file ty ret s (steps.getD []) <;> simp [hull, other] at hb
termination_by arms _ _ _ _ => sizeOf arms
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | have smaller := defaultStepsSize steps
      omega

/-- A successful estimate covers each pure result of the body. -/
theorem estimateBody_sound {file : File} {withMatch : Bool} {ty : String} :
    ∀ {s : Scope} {env : Env} {ret : Value} {steps : List Step} {b : Bounds} {r : Result},
      Models s env → estimateBody file ty ret s steps = .known b →
      SourceEvaluatesBody file withMatch env steps ret ty r → b.contains r
  | _, _, ret, [], _, _, hs, hb, .ret he => estimate_sound hs ret (by simpa only [estimateBody] using hb) he
  | _, _, _, .bind _ _ value :: _, _, _, hs, hb, .bind hv hbody => by
    simp only [estimateBody] at hb
    split at hb <;> try contradiction
    rename_i i hi
    exact estimateBody_sound (hs.bind _ (by
      intro j hj
      cases hj
      exact estimate_sound hs value hi hv)) hb hbody
termination_by _ _ ret steps _ _ _ _ _ => sizeOf ret + sizeOf steps
end

end Buttermilk.Verification
