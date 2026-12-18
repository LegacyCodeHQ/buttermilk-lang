import Buttermilk.Estimate
import Buttermilk.VerificationCheck

/-! Prove a postcondition over the full permitted input interval, independently
of the arguments supplied by a program or its tests. -/

namespace Buttermilk.Verification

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

def postOutcome (file : File) (f : FnDecl) (p : ParamDecl) (c : Predicate) : Outcome :=
  let bad := fun (why : String) => .failed {
    id := ErrorId.K5, position := c.subject.position, found := Found.text c.subject.text
    message := s!"cannot prove `{describe c}` for `{f.name.text}`: {why}"
    fix := "check the return expression and the permitted inputs" }
  match bodyBounds file f.result.text f.returnValue
      [(p.name.text, some (input f.pre))] f.steps with
  | .unknown => bad "the return expression has no proven bound"
  | .overflow pos => .failed {
      id := .K6, position := pos, found := .text "-"
      message := s!"subtraction in `{f.name.text}` may exceed the range of `int`"
      fix := "restrict the inputs or change the subtraction" }
  | .known b =>
    if lower c ≤ b.lo then .proved ⟨b.lo, some b.hi⟩
    else bad s!"the lower bound is {b.lo}, need at least {lower c}"

/-- Every body result for every admitted integer satisfies its declared guarantee.
The checker has already established the unary signature. -/
theorem postcondition_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (ok : (postOutcome file f p c).error? = none) (hp : f.params = [p]) (hc : f.post = some c)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ Holds c y := by
  unfold postOutcome at ok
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
def forwards (file : File) : Nat → FnDecl → ParamDecl → Predicate → Option Int
  | 0, _, _, _ => none
  | fuel + 1, f, p, c =>
    match f.steps, f.returnValue with
    | [], .call name [arg] =>
      match file.fnNamed? name.text with
      | some g =>
        match g.params, g.post with
        | [q], some d =>
          match estimate file [(p.name.text, some (input f.pre))] q.type.text arg with
          | .known b =>
            if ((input g.pre).lo ≤ b.lo ∧ b.hi ≤ intMax ∧ lower c ≤ lower d) ∧
              ((postOutcome file g q d).error?.isNone || (forwards file fuel g q d).isSome) = true
            then some (lower d) else none
          | _ => none
        | _, _ => none
      | none => none
    | _, _ => none

/-- Every result of a checked direct return meets the caller's guarantee. -/
theorem forwards_sound {file : File} (fuel : Nat) {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (hp : f.params = [p]) {bound : Int} (ok : forwards file fuel f p c = some bound)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ Holds c y ∧ bound ≤ y := by
  induction fuel generalizing f p c x r bound with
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
    split at ok <;> try contradiction
    rename_i accepted
    obtain ⟨⟨blo, bhi, goal⟩, checked⟩ := accepted
    cases ok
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
          obtain ⟨n, hn, hlo, hhi⟩ := estimate_sound hs _ hb argEval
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
            · cases hnext : forwards file fuel g q d with
              | none => simp [hnext] at next
              | some _ =>
                obtain ⟨z, hz, hdz, _⟩ := ih hparams hnext ha body
                exact ⟨z, hz, hdz⟩
          exact ⟨y, hy, (holds_iff _ _).mpr (Int.le_trans goal ((holds_iff _ _).mp hd)), (holds_iff _ _).mp hd⟩

/-- The validity checker excludes cycles. A chain can visit at most one
function per declaration. -/
def postCheck (file : File) (f : FnDecl) (p : ParamDecl) (c : Predicate) : Check :=
  let outcome := match forwards file file.fns.length f p c with
    | some lo => .proved ⟨lo, none⟩
    | none => postOutcome file f p c
  ⟨.ensures, f.name.text, c, c.subject.position, outcome⟩

/-- A successful return check proves the declared guarantee for each admitted input. -/
theorem postCheck_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (ok : (postCheck file f p c).error? = none) (hp : f.params = [p]) (hc : f.post = some c)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ Holds c y := by
  unfold postCheck Check.error? at ok
  dsimp only at ok
  split at ok
  · obtain ⟨y, hy, holds, _⟩ := forwards_sound _ hp (by assumption) hx he
    exact ⟨y, hy, holds⟩
  · exact postcondition_sound ok hp hc hx he

def postChecks (file : File) (f : FnDecl) : List Check :=
  match f.params, f.post with
  | [p], some c => [postCheck file f p c]
  | _, _ => []

def postErrors (file : File) (f : FnDecl) : List Error :=
  (postChecks file f).filterMap Check.error?

end Buttermilk.Verification
