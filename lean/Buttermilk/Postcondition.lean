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

/-- Compare a result with the original input by comparing their difference
with the clause's mathematical bound. -/
def relativeTarget (c : Predicate) : Predicate :=
  { c with literal := "0", parameter := none }

def HoldsFor (c : Predicate) (input result : Int) : Prop :=
  if c.parameter.isSome then Holds (relativeTarget c) (result - input) else Holds c result

/-- Recognize a return expression that shifts its input by a fixed integer. -/
def shift (file : File) (ty name : String) : Value → Option Int
  | .path n [] =>
    if n.text == name && (choiceOf? file ty n.text).isNone then some 0 else none
  | .binary op left (.number text _) =>
    if op.op == .minus && (file.definedOp? ty op.op).isNone then
      (shift file ty name left).map (· - text.toInt!)
    else none
  | _ => none

theorem shift_sound {file : File} {ty name : String} (v : Value) {x k : Int} {r : Result}
    (hs : shift file ty name v = some k)
    (he : Evaluates file [(name, .number x)] v ty r) : r = .number (x + k) := by
  cases v <;> rw [shift.eq_def] at hs <;> try (dsimp at hs) <;> try contradiction
  case path n parts =>
    cases parts with
    | cons => contradiction
    | nil =>
      try (dsimp at hs)
      split at hs <;> try contradiction
      rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      cases hs
      have ha : atom file [(name, some ⟨x, x⟩)] file.values.length (.path n []) ty = some ⟨x, x⟩ := by
        rw [atom.eq_def]
        simp [← h.1, h.2]
      have hm : Models [(name, some ⟨x, x⟩)] [(name, .number x)] :=
        empty_models.bind _ (by intro b hb; cases hb; simp [Bounds.contains])
      obtain ⟨y, hy, hlo, hhi⟩ := atom_sound hm _ ha he
      simp only at hlo hhi
      rw [hy]
      congr 1
      omega
  case binary op left right =>
    cases right <;> try (dsimp at hs) <;> try contradiction
    case number text pos =>
      try (dsimp at hs)
      split at hs <;> try contradiction
      rename_i hop
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hop
      cases hk : shift file ty name left with
      | none => simp [hk] at hs
      | some delta =>
        simp [hk] at hs
        subst k
        cases he with
        | defined h _ _ _ => rw [hop.2] at h; contradiction
        | primitive _ _ hl hr =>
          have hl' := shift_sound left hk hl
          cases hl'
          cases hr
          simp [hop.1]
          omega
termination_by v

def provesReturn (file : File) (f : FnDecl) (p : ParamDecl) (c : Predicate) (b : Bounds) : Bool :=
  if c.parameter.isSome then
    f.steps.isEmpty && (shift file f.result.text p.name.text f.returnValue).any
      (fun k => (Bounds.mk k k).evidence.proves (relativeTarget c))
  else b.evidence.proves c

theorem provesReturn_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    {b : Bounds} {x y : Int} (hp : f.params = [p])
    (ok : provesReturn file f p c b = true)
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text (.number y))
    (lo : b.lo ≤ y) (hi : y ≤ b.hi) : HoldsFor c x y := by
  unfold provesReturn at ok
  unfold HoldsFor
  split at ok
  · rename_i hc
    simp only [hc, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at ok ⊢
    obtain ⟨steps, passed⟩ := ok
    cases h : shift file f.result.text p.name.text f.returnValue with
    | none => simp [h] at passed
    | some k =>
      have proven : (Bounds.mk k k).evidence.proves (relativeTarget c) = true := by
        simpa [h] using passed
      rw [hp, steps] at he
      cases he with
      | ret eval =>
        have hy := shift_sound f.returnValue h eval
        have hdiff : y - x = k := by injection hy with eq; omega
        rw [hdiff]
        exact Evidence.proves_sound proven (Bounds.evidence_contains (Int.le_refl k) (Int.le_refl k))
  · rename_i hc
    simp only [hc, ↓reduceIte, not_false_eq_true] at *
    exact Evidence.proves_sound ok (Bounds.evidence_contains lo hi)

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
    if provesReturn file f p c b then .proved b.evidence
    else bad s!"the known range is {b.lo} to {b.hi}"

/-- Every body result for every admitted integer satisfies its declared guarantee.
The checker has already established the unary signature. -/
theorem postcondition_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (ok : (postOutcome file f p c).error? = none) (hp : f.params = [p]) (hc : f.post = some c)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsFor c x y := by
  unfold postOutcome at ok
  split at ok <;> try contradiction
  rename_i b hb
  split at ok <;> try contradiction
  rename_i hlo
  rw [hp] at he
  have hs : Models [(p.name.text, some (input f.pre))] [(p.name.text, .number x)] :=
    empty_models.bind _ (by intro i hi; cases hi; exact input_contains hx)
  obtain ⟨y, hr, hy, hhi⟩ := bodyBounds_sound hs hb he
  have body := he
  rw [← hp] at body
  exact ⟨y, hr, provesReturn_sound hp hlo (hr ▸ body) hy hhi⟩

/-- A direct return may use a callee's verified guarantee. The argument
bounds must place every possible argument inside the callee's input domain. -/
def forwards (file : File) : Nat → FnDecl → ParamDecl → Predicate → Option Evidence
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
            if (c.parameter = none ∧ d.parameter = none) ∧ (intMin ≤ b.lo ∧ b.hi ≤ intMax ∧
              (g.pre.all b.evidence.proves && (clauseEvidence d).proves c) = true) ∧
              ((postOutcome file g q d).error?.isNone || (forwards file fuel g q d).isSome) = true
            then some (clauseEvidence d) else none
          | _ => none
        | _, _ => none
      | none => none
    | _, _ => none

/-- Every result of a checked direct return meets the caller's guarantee. -/
theorem forwards_sound {file : File} (fuel : Nat) {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (hp : f.params = [p]) {bound : Evidence} (ok : forwards file fuel f p c = some bound)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsFor c x y ∧ bound.contains y := by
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
    obtain ⟨⟨literalC, literalD⟩, ⟨blo, bhi, comparisons⟩, checked⟩ := accepted
    simp only [Bool.and_eq_true] at comparisons
    obtain ⟨preOk, goal⟩ := comparisons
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
          have ha : Admitted g.pre n := by
            refine ⟨Int.le_trans blo hlo, Int.le_trans hhi bhi, ?_⟩
            intro pred hpred
            have hpre : b.evidence.proves pred = true := by simpa [hpred] using preOk
            exact Evidence.proves_sound hpre (Bounds.evidence_contains hlo hhi)
          rw [← hparams] at body
          obtain ⟨y, hy, hd⟩ : ∃ y, r = .number y ∧ HoldsFor d n y := by
            simp only [Bool.or_eq_true] at checked
            rcases checked with base | next
            · exact postcondition_sound (by simpa using base) hparams hpost ha body
            · cases hnext : forwards file fuel g q d with
              | none => simp [hnext] at next
              | some _ =>
                obtain ⟨z, hz, hdz, _⟩ := ih hparams hnext ha body
                exact ⟨z, hz, hdz⟩
          have evidence := (clauseEvidence_iff d y).mpr (by simpa [HoldsFor, literalD] using hd)
          exact ⟨y, hy, by simpa [HoldsFor, literalC] using Evidence.proves_sound goal evidence, evidence⟩

/-- The validity checker excludes cycles. A chain can visit at most one
function per declaration. -/
def postCheck (file : File) (f : FnDecl) (p : ParamDecl) (c : Predicate) : Check :=
  let outcome := match forwards file file.fns.length f p c with
    | some evidence => .proved evidence
    | none => postOutcome file f p c
  ⟨.ensures, f.name.text, c, c.subject.position, outcome⟩

/-- A successful return check proves the declared guarantee for each admitted input. -/
theorem postCheck_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (ok : (postCheck file f p c).error? = none) (hp : f.params = [p]) (hc : f.post = some c)
    {x : Int} (hx : Admitted f.pre x) {r : Result}
    (he : EvaluatesBody file (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsFor c x y := by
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
