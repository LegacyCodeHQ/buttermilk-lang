import Buttermilk.CallEstimate
import Buttermilk.RelativeBounds
import Buttermilk.VerificationCheck

/-! Contracts on a function with any number of parameters other than one
(notebook: reference/verification). Each requirement bounds the parameter it
names. A guarantee compares the result with a literal, or with an integer
parameter of the result's type. -/

namespace Buttermilk.Verification

/-- The requirements that name this parameter. -/
def paramPre (f : FnDecl) (p : ParamDecl) : List Predicate :=
  f.pre.filter (·.subject.text == p.name.text)

/-- Arguments a caller may pass: each integer argument is in its parameter's
representation and type's range, and meets every requirement on that parameter. -/
def ArgsAdmitted (file : File) (f : FnDecl) : List ParamDecl → List Result → Prop
  | [], [] => True
  | p :: ps, r :: rs =>
    (intBacked file p.type.text = true →
      ∃ x, r = .number x ∧ Admitted (file.integerStorage p.type.text) (paramPre f p) x ∧
        InTypeRange file p.type.text x) ∧
    ArgsAdmitted file f ps rs
  | _, _ => False

private def scopeOf (file : File) (f : FnDecl) (params : List ParamDecl) : Scope :=
  params.map fun p =>
    (p.name.text, if intBacked file p.type.text then
      some (paramInput file p.type.text (paramPre f p)) else none)

/-- Each integer parameter starts with the values its own requirements admit,
within its type's range. Another parameter has no integer interval. -/
def contractScope (file : File) (f : FnDecl) : Scope := scopeOf file f f.params

private theorem scopeOf_sound (file : File) (f : FnDecl) :
    ∀ (params : List ParamDecl) (args : List Result), ArgsAdmitted file f params args →
      Models (scopeOf file f params) (bindParams params args)
  | [], [], _ => by simpa [scopeOf, bindParams] using empty_models
  | p :: ps, r :: rs, ⟨here, rest⟩ => by
    simp only [scopeOf, List.map_cons, bindParams]
    refine (scopeOf_sound file f ps rs rest).bind p.name.text ?_
    intro b hb
    split at hb
    · rename_i numeric
      cases hb
      obtain ⟨x, rfl, hx, inRange⟩ := here numeric
      exact paramInput_contains hx inRange
    · contradiction
  | [], _ :: _, h => by simp [ArgsAdmitted] at h
  | _ :: _, [], h => by simp [ArgsAdmitted] at h

/-- Admitted arguments are represented by the contract scope. -/
theorem contractScope_sound {file : File} {f : FnDecl} {args : List Result}
    (h : ArgsAdmitted file f f.params args) : Models (contractScope file f) (bindParams f.params args) :=
  scopeOf_sound file f f.params args h

/-- A guarantee about a result in an environment of arguments. A relational
guarantee is a claim about the result minus the named argument. -/
def HoldsWith (c : Predicate) (env : Env) (y : Int) : Prop :=
  match c.parameter with
  | none => Holds c y
  | some n => ∀ x, env.lookup n.text = some (.number x) → Holds (relativeTarget c) (y - x)

/-- The bound on the result proves a literal guarantee. A relational guarantee
needs the difference between the result and the named input. -/
def provesWith (file : File) (f : FnDecl) (s : Scope) (c : Predicate) (b : Bounds) : Bool :=
  match c.parameter with
  | none => b.evidence.proves c
  | some n =>
    let wide := file.isLong f.result.text
    match s.lookup n.text with
    | some (some xb) =>
      (!wide || decide (longMin ≤ xb.lo ∧ xb.hi ≤ longMax)) &&
        match relateBody file wide f.result.text n.text s f.steps f.returnValue with
        | .known d => d.evidence.proves (relativeTarget c)
        | _ => false
    | _ => false

theorem provesWith_sound {withMatch : Bool} {file : File} {f : FnDecl} {s : Scope} {env : Env}
    {c : Predicate} {b : Bounds} {y : Int} (hs : Models s env) (ok : provesWith file f s c b = true)
    (he : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text (.number y))
    (lo : b.lo ≤ y) (hi : y ≤ b.hi) : HoldsWith c env y := by
  unfold provesWith at ok
  unfold HoldsWith
  cases hp : c.parameter with
  | none =>
    simp only [hp] at ok
    exact Evidence.proves_sound ok (Bounds.evidence_contains lo hi)
  | some n =>
    simp only [hp] at ok
    intro x hx
    cases hl : s.lookup n.text with
    | none => simp [hl] at ok
    | some entry =>
      cases entry with
      | none => simp [hl] at ok
      | some xb =>
        simp only [hl, Bool.and_eq_true] at ok
        obtain ⟨fits, related⟩ := ok
        have model := hs n.text
        simp only [hl] at model
        obtain ⟨r, hr, x', hx', xlo, xhi⟩ := model
        rw [hx] at hr
        cases hr
        cases hx'
        have exact : wrapInteger (file.isLong f.result.text) x = x := by
          cases hw : file.isLong f.result.text
          · rfl
          · rw [hw] at fits
            have limits : longMin ≤ xb.lo ∧ xb.hi ≤ longMax := by simpa using fits
            exact wrapInteger_exact true _ (by simp; omega) (by simp; omega)
        cases hd : relateBody file (file.isLong f.result.text) f.result.text n.text s f.steps f.returnValue with
        | known d =>
          rw [hd] at related
          obtain ⟨z, hz, dlo, dhi⟩ := relateBody_sound hs hx exact hd he
          cases hz
          exact Evidence.proves_sound related (Bounds.evidence_contains dlo dhi)
        | unknown => rw [hd] at related; contradiction
        | overflow => rw [hd] at related; contradiction

def manyOutcome (file : File) (f : FnDecl) (c : Predicate) : Outcome :=
  let s := contractScope file f
  let bad := fun (why : String) => Outcome.failed {
    id := ErrorId.K5, position := c.subject.position, found := Found.text c.subject.text
    message := s!"cannot prove `{describe c}` for `{f.name.text}`: {why}"
    fix := "check the return expression and the permitted inputs" }
  match estimateCallBody file f.result.text f.returnValue s f.steps with
  | .unknown => bad "the return expression has no proven bound"
  | .overflow op rep => .failed {
      id := .K6, position := op.position, found := .text op.op.symbol
      message := s!"`{op.op.symbol}` in `{f.name.text}` may exceed the range of `{rep}`"
      fix := "restrict the inputs or change the arithmetic" }
  | .known b =>
    if provesWith file f s c b then .proved b.evidence
    else bad (match c.parameter, relateBody file (file.isLong f.result.text) f.result.text
        ((c.parameter.map (·.text)).getD "") s f.steps f.returnValue with
      | some n, .known d => s!"`result - {n.text}` ranges from {d.lo} to {d.hi}"
      | _, _ => s!"the known range is {b.lo} to {b.hi}")

def manyCheck (file : File) (f : FnDecl) (c : Predicate) : Check :=
  ⟨.ensures, f.name.text, c, c.subject.position, manyOutcome file f c⟩

/-- A successful check proves the guarantee for every admitted list of arguments. -/
theorem manyCheck_sound {withMatch : Bool} {file : File} {f : FnDecl} {c : Predicate}
    (ok : (manyCheck file f c).error? = none) {args : List Result} (hargs : ArgsAdmitted file f f.params args)
    {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsWith c (bindParams f.params args) y := by
  change (manyOutcome file f c).error? = none at ok
  unfold manyOutcome at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b hb
  split at ok <;> try contradiction
  rename_i proven
  have hs := contractScope_sound hargs
  obtain ⟨y, hr, lo, hi⟩ := estimateCallBody_sound hs hb he
  subst hr
  exact ⟨y, rfl, provesWith_sound hs proven he lo hi⟩

end Buttermilk.Verification
