import Buttermilk.Bounds

/-! Prove a postcondition over the full permitted input interval, independently
of the arguments supplied by a program or its tests. -/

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

/-- The postcondition fragment has no calls or user-defined operations. -/
def estimate (file : File) (s : Scope) (ty : String) : Value → Estimate
  | .binary op a b =>
    if op.op == .minus && (file.definedOp? ty op.op).isNone then
      difference op.position (estimate file s ty a) (estimate file s ty b)
    else .unknown
  | v => match atom file s file.values.length v ty with
    | some b => .known b
    | none => .unknown

/-- An expression evaluated in a represented environment stays in its bounds. -/
theorem estimate_sound {file : File} {s : Scope} {env : Env} (hs : Models s env)
    {ty : String} (v : Value) {b : Bounds} {r : Result}
    (hb : estimate file s ty v = .known b) (he : Evaluates file env v ty r) :
    b.contains r := by
  cases v <;> simp only [estimate] at hb
  all_goals try
    split at hb
    · cases hb
      exact atom_sound hs file.values.length (by assumption) he
    · contradiction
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
termination_by v

/-- Keep the bounds of each local until the return. -/
def bodyBounds (file : File) (ty : String) (ret : Value) : Scope → List Step → Estimate
  | s, [] => estimate file s ty ret
  | s, .bind n t v :: rest =>
    match estimate file s t.text v with
    | .known b => bodyBounds file ty ret ((n.text, some b) :: s) rest
    | .overflow p => .overflow p
    | .unknown => .unknown
  | _, _ => .unknown

/-- The return bound covers every result in the language's body semantics. -/
theorem bodyBounds_sound {file : File} {s : Scope} {env : Env} {ret : Value}
    {ty : String} {steps : List Step} {b : Bounds} {r : Result}
    (hs : Models s env) (hb : bodyBounds file ty ret s steps = .known b)
    (he : EvaluatesBody file env steps ret ty r) : b.contains r := by
  induction steps generalizing s env with
  | nil =>
    cases he with
    | ret h => exact estimate_sound hs ret hb h
  | cons step rest ih =>
    cases he with
    | bind hv hbody =>
      simp only [bodyBounds] at hb
      split at hb <;> try contradiction
      rename_i i hi
      exact ih (hs.bind _ (by
        intro j hj
        cases hj
        exact estimate_sound hs _ hi hv)) hb hbody

/-- The domain is the intersection of the requirement and the signed int range. -/
def input (pre : Option Predicate) : Bounds :=
  ⟨match pre with | none => intMin | some c => max intMin (lower c), intMax⟩

/-- No precondition means every representable integer is admitted. -/
def Admitted (pre : Option Predicate) (x : Int) : Prop :=
  intMin ≤ x ∧ x ≤ intMax ∧ ∀ c, pre = some c → Holds c x

theorem input_contains {pre : Option Predicate} {x : Int} (h : Admitted pre x) :
    (input pre).contains (.number x) := by
  cases pre <;> simp [Admitted, Bounds.contains, input, holds_iff] at h ⊢ <;> omega

def postErrors (file : File) (f : FnDecl) : List Error :=
  match f.post, f.params with
  | some c, [p] =>
    let bad := fun (why : String) => [{
      id := ErrorId.K5, position := c.subject.position, found := Found.text (describe c)
      message := s!"cannot prove the postcondition of `{f.name.text}`: {why}"
      fix := "check the return expression and the permitted inputs" : Error }]
    match bodyBounds file f.result.text f.returnValue
        [(p.name.text, some (input f.pre))] f.steps with
    | .unknown => bad "expected literals, names or subtraction"
    | .overflow pos => [{
        id := .K6, position := pos, found := .text "-"
        message := s!"subtraction in `{f.name.text}` may exceed the range of `int`"
        fix := "restrict the inputs or change the subtraction" }]
    | .known b =>
      if lower c ≤ b.lo then []
      else bad s!"the lower bound is {b.lo}, need at least {lower c}"
  | _, _ => []

/-- Every body result for every admitted integer satisfies its declared guarantee.
The checker has already established the unary signature. -/
theorem postcondition_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (ok : postErrors file f = []) (hp : f.params = [p]) (hc : f.post = some c)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ Holds c y := by
  simp only [postErrors, hp, hc] at ok
  split at ok <;> try contradiction
  rename_i b hb
  split at ok <;> try contradiction
  rename_i hlo
  rw [hp] at he
  have hs : Models [(p.name.text, some (input f.pre))] [(p.name.text, .number x)] :=
    empty_models.bind _ (by intro i hi; cases hi; exact input_contains hx)
  obtain ⟨y, hr, hy, _⟩ := bodyBounds_sound hs hb he
  exact ⟨y, hr, (holds_iff _ _).mpr (Int.le_trans hlo hy)⟩

end Buttermilk.Verification
