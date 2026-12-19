import Buttermilk.Bounds

namespace Buttermilk.Verification

/-- A failed proof distinguishes unsupported expressions from possible overflow. -/
inductive Estimate where
  | known (bounds : Bounds)
  | unknown
  | overflow (position : Position)

/-- Subtract opposite endpoints. An intermediate overflow cannot be repaired by
a later subtraction, even if the final mathematical value would fit. -/
def difference (pos : Position) : Estimate → Estimate → Estimate
  | .known a, .known b =>
    let d : Bounds := ⟨a.lo - b.hi, a.hi - b.lo⟩
    if intMin ≤ d.lo ∧ d.hi ≤ intMax then .known d else .overflow pos
  | .overflow p, _ | _, .overflow p => .overflow p
  | _, _ => .unknown

/-- Every accepted subtraction encloses its mathematical result and fits an int. -/
theorem difference_sound {a b d : Bounds} {x y : Int} {pos : Position}
    (h : difference pos (.known a) (.known b) = .known d)
    (hx : a.contains (.number x)) (hy : b.contains (.number y)) :
    d.contains (.number (x - y)) ∧ intMin ≤ x - y ∧ x - y ≤ intMax := by
  simp only [difference] at h
  split at h
  · cases h
    simp [Bounds.contains] at hx hy ⊢
    omega
  · contradiction

/-- The interval containing both arm results, or the reason a bound is missing. -/
private def hull : Estimate → Estimate → Estimate
  | .known a, .known b => .known ⟨min a.lo b.lo, max a.hi b.hi⟩
  | .overflow p, _ | _, .overflow p => .overflow p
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
    if op.op == .minus && (file.definedOp? ty op.op).isNone then
      difference op.position (estimate file s ty a) (estimate file s ty b)
    else .unknown
  | .matchValue _ arms _ => estimateArms file s ty arms
  | .ifValue _ _ _ _ ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    hull (estimateBody file ty yes s (yesSteps.getD [])) (estimateBody file ty no s (noSteps.getD []))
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
    | .overflow p => .overflow p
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
  case ifValue op left right operandType yes no position =>
    obtain ⟨yesSteps, yesValue⟩ := yes
    obtain ⟨noSteps, noValue⟩ := no
    cases he with
    | ifValue _ _ _ body =>
      simp only [estimate] at hb
      dsimp only at body
      cases yesBound : estimateBody file ty yesValue s (yesSteps.getD []) <;>
        cases noBound : estimateBody file ty noValue s (noSteps.getD []) <;>
        rw [yesBound, noBound] at hb <;> try contradiction
      split at body
      · exact hull_contains hb (.inl ⟨_, rfl, estimateBody_sound hs yesBound body⟩)
      · exact hull_contains hb (.inr ⟨_, rfl, estimateBody_sound hs noBound body⟩)
  case matchValue subject arms position =>
    cases he with
    | matchLocal _ _ selected body | matchGlobal _ _ _ _ selected body =>
      exact estimateArms_sound hs (List.mem_of_find?_eq_some selected) hb body
  case binary op left right =>
    split at hb <;> try contradiction
    rename_i hop
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hop
    cases hl : estimate file s ty left <;> cases hr : estimate file s ty right <;>
      rw [hl, hr] at hb <;> try contradiction
    cases he with
    | defined hd _ _ _ => rw [hop.2] at hd; contradiction
    | primitive _ _ ha hc =>
      rw [hop.1]
      exact (difference_sound hb (estimate_sound hs left hl ha) (estimate_sound hs right hr hc)).1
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
