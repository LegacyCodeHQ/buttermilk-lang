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

def postErrors (file : File) (f : FnDecl) : List Error :=
  match f.post, f.params with
  | some c, [p] =>
    let bad := fun (why : String) => [{
      id := ErrorId.K5, position := c.subject.position, found := Found.text c.subject.text
      message := s!"cannot prove `{describe c}` for `{f.name.text}`: {why}"
      fix := "check the return expression and the permitted inputs" : Error }]
    match bodyBounds file f.result.text f.returnValue
        [(p.name.text, some (input f.pre))] f.steps with
    | .unknown => bad "the return expression has no proven bound"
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

/-- A direct return may use a callee's verified guarantee. The argument
bounds must place every possible argument inside the callee's input domain. -/
def forwards (file : File) : Nat → FnDecl → ParamDecl → Predicate → Bool
  | 0, _, _, _ => false
  | fuel + 1, f, p, c =>
    match f.steps, f.returnValue with
    | [], .call name [arg] =>
      match file.fnNamed? name.text with
      | some g =>
        match g.params, g.post with
        | [q], some d =>
          match atom file [(p.name.text, some (input f.pre))] file.values.length arg q.type.text with
          | some b =>
            decide ((input g.pre).lo ≤ b.lo ∧ b.hi ≤ intMax ∧ lower c ≤ lower d) &&
              ((postErrors file g).isEmpty || forwards file fuel g q d)
          | none => false
        | _, _ => false
      | none => false
    | _, _ => false

/-- Every result of a checked direct return meets the caller's guarantee. -/
theorem forwards_sound {file : File} (fuel : Nat) {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (hp : f.params = [p]) (ok : forwards file fuel f p c = true)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ Holds c y := by
  induction fuel generalizing f p c x r with
  | zero => simp [forwards] at ok
  | succ fuel ih =>
    simp only [forwards] at ok
    split at ok <;> try contradiction
    rename_i name arg hsteps hret
    split at ok <;> try contradiction
    rename_i g hg
    split at ok <;> try contradiction
    rename_i q d hparams hpost
    split at ok <;> try contradiction
    rename_i b hb
    simp only [Bool.and_eq_true] at ok
    obtain ⟨limits, checked⟩ := ok
    have ⟨blo, bhi, goal⟩ := of_decide_eq_true limits
    rw [hp, hsteps, hret] at he
    cases he with
    | ret h =>
      cases h with
      | call found args body =>
        rw [hg] at found
        cases found
        rw [hparams] at args body
        cases args with
        | cons argEval rest =>
          cases rest
          have hs : Models [(p.name.text, some (input f.pre))] [(p.name.text, .number x)] :=
            empty_models.bind _ (by intro i hi; cases hi; exact input_contains hx)
          obtain ⟨n, hn, hlo, hhi⟩ := atom_sound hs _ hb argEval
          subst_vars
          have hmin : intMin ≤ (input g.pre).lo := by
            cases g.pre <;> simp only [input] <;> omega
          have ha : Admitted g.pre n := by
            refine ⟨Int.le_trans hmin (Int.le_trans blo hlo), Int.le_trans hhi bhi, ?_⟩
            intro pred hpred
            apply (holds_iff _ _).mpr
            exact Int.le_trans (by simp only [input, hpred]; omega) (Int.le_trans blo hlo)
          rw [← hparams] at body
          obtain ⟨y, hy, hd⟩ : ∃ y, r = .number y ∧ Holds d y := by
            simp only [Bool.or_eq_true] at checked
            rcases checked with base | next
            · exact postcondition_sound (by simpa using base) hparams hpost ha body
            · exact ih hparams next ha body
          exact ⟨y, hy, (holds_iff _ _).mpr (Int.le_trans goal ((holds_iff _ _).mp hd))⟩

/-- The validity checker excludes cycles. A chain can visit at most one
function per declaration. -/
def composedPostErrors (file : File) (f : FnDecl) : List Error :=
  match f.params, f.post with
  | [p], some c =>
    if forwards file file.fns.length f p c then [] else postErrors file f
  | _, _ => postErrors file f

end Buttermilk.Verification
