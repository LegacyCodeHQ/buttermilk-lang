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

/-- A type's range as bounds, for a type stored as an integer with a range
(notebook: reference/types). -/
def typeRange (file : File) (ty : String) : Option Bounds :=
  match file.typeNamed? ty with
  | some t =>
    match t.body, t.limits with
    | .stored rep, some (lo, hi) => if rep.text == "string" then none else some ⟨lo.text.toInt!, hi.text.toInt! - 1⟩
    | _, _ => none
  | none => none

/-- A name or part read at a type with a range is in the range. -/
theorem typeRange_sound {file : File} {ty : String} {b : Bounds} {withMatch : Bool} {env : Env}
    {head : Name} {parts : List Name} {r : Result} (hr : typeRange file ty = some b)
    (he : SourceEvaluates file withMatch env (.path head parts) ty r) : b.contains r := by
  unfold typeRange at hr
  cases ht : file.typeNamed? ty with
  | none => simp [ht] at hr
  | some t =>
    simp only [ht] at hr
    cases hb : t.body with
    | stored rep =>
      cases hl : t.limits with
      | none => simp [hb, hl] at hr
      | some ends =>
        obtain ⟨lo, hi⟩ := ends
        simp only [hb, hl] at hr
        split at hr
        · contradiction
        · rename_i notString
          cases hr
          have inRange : ∀ x, admitsResult file ty x = true →
              (Bounds.mk lo.text.toInt! (hi.text.toInt! - 1)).contains x := by
            intro x hx
            unfold admitsResult at hx
            simp only [ht, hb] at hx
            cases x with
            | number n =>
              simp only [TypeDecl.admits, hl, Bool.and_eq_true, decide_eq_true_eq] at hx
              exact ⟨n, rfl, by dsimp; omega, by dsimp; omega⟩
            | _ => simp_all
          cases he with
          | tagAlone hc =>
            unfold choiceOf? at hc
            rw [ht] at hc
            obtain ⟨tn, tbody, tl⟩ := t
            simp only at hb
            subst hb
            simp at hc
          | param _ _ _ hadm => exact inRange _ hadm
          | value _ _ _ _ _ hadm => exact inRange _ hadm
    | _ => simp [hb] at hr

/-- An integer is in its type's range, or the type has none. The boundary
checks a platform's values, and Buttermilk makes none outside the range. -/
def InTypeRange (file : File) (ty : String) (x : Int) : Prop :=
  ∀ b, typeRange file ty = some b → b.contains (.number x)

/-- A value the type admits is in its range. -/
theorem inTypeRange_of_admits {file : File} {ty : String} {x : Int}
    (h : ∀ t, file.typeNamed? ty = some t → t.admits x = true) : InTypeRange file ty x := by
  intro b hr
  unfold typeRange at hr
  cases ht : file.typeNamed? ty with
  | none => simp [ht] at hr
  | some t =>
    simp only [ht] at hr
    have hx := h t ht
    cases hb : t.body with
    | stored rep =>
      cases hl : t.limits with
      | none => simp [hb, hl] at hr
      | some ends =>
        obtain ⟨lo, hi⟩ := ends
        simp only [hb, hl] at hr
        split at hr
        · contradiction
        · cases hr
          simp only [TypeDecl.admits, hl, Bool.and_eq_true, decide_eq_true_eq] at hx
          exact ⟨x, rfl, by dsimp; omega, by dsimp; omega⟩
    | _ => simp [hb] at hr

/-- A parameter starts with the values its requirements admit, narrowed to its
type's range. -/
def paramInput (file : File) (ty : String) (pre : List Predicate) : Bounds :=
  let b := input (file.integerStorage ty) pre
  match typeRange file ty with
  | some r => ⟨max b.lo r.lo, min b.hi r.hi⟩
  | none => b

theorem paramInput_contains {file : File} {ty : String} {pre : List Predicate} {x : Int}
    (hx : Admitted (file.integerStorage ty) pre x) (hr : InTypeRange file ty x) :
    (paramInput file ty pre).contains (.number x) := by
  have hb := input_contains hx
  unfold paramInput
  cases h : typeRange file ty with
  | none => simpa [h] using hb
  | some r =>
    obtain ⟨n, hn, l1, h1⟩ := hb
    obtain ⟨m, hm, l2, h2⟩ := hr r h
    injection hn with hn
    injection hm with hm
    subst hn hm
    exact ⟨x, rfl, by dsimp; omega, by dsimp; omega⟩

/-- Every possible value is in the type's range. -/
def withinType (file : File) (ty : String) (b : Bounds) : Bool :=
  match typeRange file ty with
  | some r => decide (r.lo ≤ b.lo ∧ b.hi ≤ r.hi)
  | none => true

theorem withinType_sound {file : File} {ty : String} {b : Bounds} {x : Int}
    (ok : withinType file ty b = true) (lo : b.lo ≤ x) (hi : x ≤ b.hi) : InTypeRange file ty x := by
  intro r hr
  unfold withinType at ok
  simp only [hr, decide_eq_true_eq] at ok
  exact ⟨x, rfl, by omega, by omega⟩

/-- Narrow what is known of a name or part to its type's range. -/
def narrowToType (file : File) (ty : String) : Value → Estimate → Estimate
  | .path .., e =>
    match typeRange file ty, e with
    | some r, .known b => .known ⟨max b.lo r.lo, min b.hi r.hi⟩
    | some r, .unknown => .known r
    | _, e => e
  | _, e => e

theorem narrowToType_sound {file : File} {ty : String} {v : Value} {e : Estimate} {b : Bounds} {r : Result}
    (base : ∀ b, e = .known b → b.contains r)
    (inType : ∀ head parts rb, v = .path head parts → typeRange file ty = some rb → rb.contains r)
    (hb : narrowToType file ty v e = .known b) : b.contains r := by
  cases v
  case path head parts =>
    unfold narrowToType at hb
    cases hr : typeRange file ty with
    | none => simp only [hr] at hb; exact base b hb
    | some rb =>
      have hin := inType head parts rb rfl hr
      cases e with
      | known eb =>
        simp only [hr, Estimate.known.injEq] at hb
        subst hb
        obtain ⟨n, rfl, l1, h1⟩ := base eb rfl
        obtain ⟨m, hm, l2, h2⟩ := hin
        cases hm
        exact ⟨n, rfl, by dsimp; omega, by dsimp; omega⟩
      | unknown => simp only [hr, Estimate.known.injEq] at hb; subst hb; exact hin
      | overflow => simp [hr] at hb
  all_goals (simp only [narrowToType] at hb; exact base b hb)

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
  | v => narrowToType file ty v (match atom file s file.values.length v ty with
    | some b => .known b
    | none => .unknown)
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
    refine narrowToType_sound (fun b' hb' => ?_) (fun head parts rb hv hr => ?_) hb
    · revert hb'
      split
      · intro hb'
        cases hb'
        exact atom_sound hs file.values.length (by assumption) he
      · intro hb'
        cases hb'
    · cases hv <;> exact typeRange_sound hr he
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
