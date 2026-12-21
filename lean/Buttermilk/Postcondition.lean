import Buttermilk.CallEstimate
import Buttermilk.FieldPostcondition
import Buttermilk.FieldAddition
import Buttermilk.RelativeBounds
import Buttermilk.ParameterContracts
import Buttermilk.Precondition

/-! Prove a postcondition over the full permitted input interval, independently
of the arguments supplied by a program or its tests. -/

namespace Buttermilk.Verification

/-- A bare returned local can use the field facts gathered as each binding is evaluated. -/
private def returnedLocalEvidence (file : File) (ty : String) (field : Name) (ret : Value) :
    Scope → RecordScope → List Step → Option Evidence
  | s, records, [] =>
    match ret with
    | .path _ [] => initializerFieldEvidence file s records ty field ret
    | _ => none
  | s, records, .bind n t v :: rest =>
    returnedLocalEvidence file ty field ret (bindLocal file s n t v) (bindRecord file s records n t v) rest
  | _, _, _ => none

private theorem returnedLocalEvidence_sound {file : File} {ty : String} {field : Name} {ret : Value}
    {e : Evidence} {r : Result} {withMatch : Bool} (listOK : ListOK file) (shape : HasShape file r ty) :
    ∀ {s : Scope} {records : RecordScope} {env : Env} {steps : List Step},
      Models s env → RecordModels records env → RecordEvidenceModels file records env →
      returnedLocalEvidence file ty field ret s records steps = some e →
      SourceEvaluatesBody file withMatch env steps ret ty r →
      ∃ x, r.project [field] = some (.number x) ∧ e.contains x
  | _, _, _, [], hs, hr, facts, known, .ret ev => by
    cases ret <;> try simp [returnedLocalEvidence] at known
    case path root parts =>
      cases parts with
      | cons => simp [returnedLocalEvidence] at known
      | nil =>
        exact initializerFieldEvidence_sound listOK hs hr facts
          (by simpa only [returnedLocalEvidence] using known) ev shape
  | _, _, _, .bind _ _ _ :: _, hs, hr, facts, known, .bind value body =>
    returnedLocalEvidence_sound listOK shape (bindLocal_sound hs value) (bindRecord_sound hs hr value)
      (bindRecordEvidence_sound listOK hs hr facts value) known body
  | _, _, _, .call .. :: _, _, _, _, known, _ => by simp [returnedLocalEvidence] at known
  | _, _, _, .ask .. :: _, _, _, _, known, _ => by simp [returnedLocalEvidence] at known

private def rangeFieldEvidence (file : File) (f : FnDecl) (field : Name) : Option Evidence :=
  (conditionalFieldEvidence file f field).orElse fun _ =>
    returnedLocalEvidence file f.result.text field f.returnValue (contractScope file f) (paramRecords file f) f.steps

private theorem rangeFieldEvidence_sound {file : File} {f : FnDecl} {field : Name}
    {e : Evidence} {args : List Result} {r : Result} {withMatch : Bool}
    (known : rangeFieldEvidence file f field = some e)
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args))
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  cases candidate : conditionalFieldEvidence file f field with
  | some fact =>
    simp [rangeFieldEvidence, candidate] at known
    subst fact
    exact conditionalFieldEvidence_sound candidate listOK (.inl shapes) hargs hfields he
  | none =>
    exact returnedLocalEvidence_sound listOK shape (contractScope_sound hargs) (paramRecords_sound hfields)
      (by simp [RecordEvidenceModels, paramRecords])
      (by simpa [rangeFieldEvidence, candidate] using known) he

/-- Check a guarantee of a function with field ranges against every admitted input. -/
def rangeOutcome (file : File) (f : FnDecl) (c : Predicate) : Outcome :=
  let bad := fun (why : String) => Outcome.failed {
    id := ErrorId.K5, position := c.subject.position, found := Found.text c.subject.text
    message := s!"cannot prove `{describe c}` for `{f.name.text}`: {why}"
    fix := "check the return expression and the permitted inputs" }
  let estimate := match c.field with
    | some field => resultFieldBody file f.result.text field f.returnValue (paramFields file f) (contractScope file f) f.steps
    | none => estimateCallBodyIn file f.result.text f.returnValue (paramFields file f) (contractScope file f) f.steps
  match estimate with
  | .unknown =>
    match c.field.bind (rangeFieldEvidence file f) with
    | some e =>
      if e.proves c then .proved e
      else if (c.field.bind (conditionalFieldEvidence file f)).isSome then
        bad "a return path admits a value outside the guarantee"
      else bad "the known field bounds do not establish the guarantee"
    | none => bad "the return expression has no proven bound"
  | .overflow op rep => .failed {
      id := .K6, position := op.position, found := .text op.op.symbol
      message := s!"`{op.op.symbol}` in `{f.name.text}` may exceed the range of `{rep}`"
      fix := "restrict the inputs or change the arithmetic" }
  | .known b =>
    if b.evidence.proves c then .proved b.evidence
    else bad s!"the known range is {b.lo} to {b.hi}"

def rangeCheck (file : File) (f : FnDecl) (c : Predicate) : Check :=
  ⟨.ensures, f.name.text, c, c.subject.position, rangeOutcome file f c⟩

/-- A checked guarantee on a field of the result holds for every result of the body,
given arguments that meet the function's requirements. -/
theorem rangeCheck_field_sound {withMatch : Bool} {file : File} {f : FnDecl} {c : Predicate} {field : Name}
    (ok : (rangeCheck file f c).error? = none) (hc : c.field = some field)
    (listOK : ListOK file) {args : List Result} (shapes : ShapeArgs file args f.params)
    (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args)) {r : Result}
    (shape : HasShape file r f.result.text)
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ x, r.project [field] = some (.number x) ∧ Holds c x := by
  change (rangeOutcome file f c).error? = none at ok
  unfold rangeOutcome at ok
  simp only [hc, Option.bind] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i e known
    split at ok <;> try contradiction
    · rename_i proves
      obtain ⟨x, projected, contains⟩ :=
        rangeFieldEvidence_sound known listOK shapes shape hargs hfields he
      exact ⟨x, projected, Evidence.proves_sound proves contains⟩
    · split at ok <;> contradiction
  · contradiction
  · rename_i b known
    split at ok <;> try contradiction
    rename_i proves
    obtain ⟨x, projected, lo, hi⟩ :=
      resultFieldBody_sound (contractScope_sound hargs) (paramFields_sound hfields) known he
    exact ⟨x, projected, Evidence.proves_sound proves (Bounds.evidence_contains lo hi)⟩

/-- A checked guarantee on an integer result holds for every result of the body,
given arguments that meet the function's requirements. -/
theorem rangeCheck_result_sound {withMatch : Bool} {file : File} {f : FnDecl} {c : Predicate}
    (ok : (rangeCheck file f c).error? = none) (hc : c.field = none)
    {args : List Result} (hargs : ArgsAdmitted file f f.params args)
    (hfields : FieldArgsAdmitted file f (bindParams f.params args)) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ x, r = .number x ∧ Holds c x := by
  change (rangeOutcome file f c).error? = none at ok
  unfold rangeOutcome at ok
  simp only [hc, Option.bind] at ok
  split at ok <;> try contradiction
  rename_i b known
  split at ok <;> try contradiction
  rename_i proves
  obtain ⟨x, rfl, lo, hi⟩ :=
    estimateCallBodyIn_sound (contractScope_sound hargs) (paramFields_sound hfields) known he
  exact ⟨x, rfl, Evidence.proves_sound proves (Bounds.evidence_contains lo hi)⟩

/-- Use composed call summaries for int and local exact changes for long. -/
private def returnShift (file : File) (wide : Bool) (ty : String) (ret : Value) (scope : ShiftScope)
    (steps : List Step) : Option Int :=
  if wide then bodyShift file true ty ret scope steps else composedBodyShift file ty ret scope steps

private theorem returnShift_sound {withMatch wide : Bool} {file : File} {ty : String} {ret : Value}
    {scope : ShiftScope} {env : Env} {steps : List Step} {x k : Int} {r : Result}
    (model : ShiftModels wide scope env x) (checked : returnShift file wide ty ret scope steps = some k)
    (eval : SourceEvaluatesBody file withMatch env steps ret ty r) : r = .number (wrapInteger wide (x + k)) := by
  cases wide
  · exact composedBodyShift_sound model checked eval
  · exact bodyShift_sound model checked eval

def provesReturn (file : File) (f : FnDecl) (p : ParamDecl) (c : Predicate) (b : Bounds) : Bool :=
  if c.parameter.isSome then
    let wide := file.isLong f.result.text
    let inputs := paramInput file p.type.text f.pre
    (file.isLong p.type.text == wide) &&
      ((returnShift file wide f.result.text f.returnValue [(p.name.text, some 0)] f.steps).any (fun k =>
        (!wide || decide (longMin ≤ inputs.lo + k ∧ inputs.hi + k ≤ longMax)) &&
          (Bounds.mk k k).evidence.proves (relativeTarget c)) ||
       match relateBody file wide f.result.text p.name.text [(p.name.text, some inputs)] f.steps f.returnValue with
       | .known d => d.evidence.proves (relativeTarget c)
       | _ => false)
  else b.evidence.proves c

theorem provesReturn_sound {withMatch : Bool} {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    {b : Bounds} {x y : Int} (hp : f.params = [p])
    (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    (inRange : InTypeRange file p.type.text x)
    (ok : provesReturn file f p c b = true)
    (he : SourceEvaluatesBody file withMatch (bindParams f.params [.number x]) f.steps f.returnValue f.result.text (.number y))
    (lo : b.lo ≤ y) (hi : y ≤ b.hi) : HoldsFor c x y := by
  unfold provesReturn at ok
  unfold HoldsFor
  split at ok
  · rename_i hc
    simp only [hc, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ok ⊢
    obtain ⟨same, accepted⟩ := ok
    generalize hw : file.isLong f.result.text = wide at same accepted
    rw [hp] at he
    have inputExact : wrapInteger wide x = x := by
      apply wrapInteger_exact
      · simpa [File.integerStorage, integerMin, same] using hx.1
      · simpa [File.integerStorage, integerMax, same] using hx.2.1
    simp only [Bool.or_eq_true] at accepted
    rcases accepted with accepted | related
    case inr =>
      cases hr : relateBody file wide f.result.text p.name.text
          [(p.name.text, some (paramInput file p.type.text f.pre))] f.steps f.returnValue with
      | known d =>
        rw [hr] at related
        have model : Models [(p.name.text, some (paramInput file p.type.text f.pre))]
            (bindParams [p] [.number x]) :=
          empty_models.bind _ (by intro i hi; cases hi; exact paramInput_contains hx inRange)
        obtain ⟨z, hz, lo, hi⟩ := relateBody_sound model (by simp [bindParams]) inputExact hr he
        cases hz
        exact Evidence.proves_sound related (Bounds.evidence_contains lo hi)
      | unknown => rw [hr] at related; contradiction
      | overflow => rw [hr] at related; contradiction
    cases h : returnShift file wide f.result.text f.returnValue [(p.name.text, some 0)] f.steps with
    | none => simp [h] at accepted
    | some k =>
      simp only [h, Option.any_some, Bool.and_eq_true] at accepted
      obtain ⟨fits, proven⟩ := accepted
      have model : ShiftModels wide [(p.name.text, some 0)] (bindParams [p] [.number x]) x := by
        have empty : ShiftModels wide [] [] x := by simp [ShiftModels]
        exact empty.bind _ (by intro k hk; cases hk; simp [inputExact])
      have hy := returnShift_sound model h he
      have exactResult : wrapInteger wide (x + k) = x + k := by
        cases wide
        · rfl
        · have limits := of_decide_eq_true (by simpa using fits :
            decide (longMin ≤ (paramInput file p.type.text f.pre).lo + k ∧
              (paramInput file p.type.text f.pre).hi + k ≤ longMax) = true)
          obtain ⟨_, hn, lower, upper⟩ := paramInput_contains hx inRange
          cases hn
          exact wrapInteger_exact true _ (by simp; omega) (by simp; omega)
      rw [exactResult] at hy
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
  match estimateCallBody file f.result.text f.returnValue
      [(p.name.text, some (paramInput file p.type.text f.pre))] f.steps with
  | .unknown => bad "the return expression has no proven bound"
  | .overflow op rep => .failed {
      id := .K6, position := op.position, found := .text op.op.symbol
      message := s!"`{op.op.symbol}` in `{f.name.text}` may exceed the range of `{rep}`"
      fix := "restrict the inputs or change the arithmetic" }
  | .known b =>
    if provesReturn file f p c b then .proved b.evidence
    else bad (match c.parameter, relateBody file (file.isLong f.result.text) f.result.text p.name.text
        [(p.name.text, some (paramInput file p.type.text f.pre))] f.steps f.returnValue with
      | some n, .known d => s!"`result - {n.text}` ranges from {d.lo} to {d.hi}"
      | _, _ => s!"the known range is {b.lo} to {b.hi}")

/-- Every body result for every admitted integer satisfies its declared guarantee.
The checker has already established the unary signature. -/
theorem postcondition_sound {withMatch : Bool} {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (ok : (postOutcome file f p c).error? = none) (hp : f.params = [p])
    {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    (inRange : InTypeRange file p.type.text x) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsFor c x y := by
  unfold postOutcome at ok
  split at ok <;> try contradiction
  rename_i b hb
  split at ok <;> try contradiction
  rename_i hlo
  rw [hp] at he
  have hs : Models [(p.name.text, some (paramInput file p.type.text f.pre))] [(p.name.text, .number x)] :=
    empty_models.bind _ (by intro i hi; cases hi; exact paramInput_contains hx inRange)
  obtain ⟨y, hr, hy, hhi⟩ := estimateCallBody_sound hs hb he
  have body := he
  rw [← hp] at body
  exact ⟨y, hr, provesReturn_sound hp hx inRange hlo (hr ▸ body) hy hhi⟩

/-- A direct return may use a callee's verified guarantee. The argument
bounds must place every possible argument inside the callee's input domain. -/
def forwards (file : File) : Nat → FnDecl → ParamDecl → Predicate → Option Evidence
  | 0, _, _, _ => none
  | fuel + 1, f, p, c =>
    match f.steps, f.returnValue with
    | [], .call name [arg] =>
      match file.fnNamed? name.text with
      | some g =>
        match g.params, g.post.find? (fun d => d.parameter.isNone && (clauseEvidence d).proves c) with
        | [q], some d =>
          match estimate file [(p.name.text, some (paramInput file p.type.text f.pre))] q.type.text arg with
          | .known b =>
            if (c.parameter = none ∧ d.parameter = none) ∧ (integerMin (file.integerStorage q.type.text) ≤ b.lo ∧ b.hi ≤ integerMax (file.integerStorage q.type.text) ∧
              (g.pre.all b.evidence.proves && (clauseEvidence d).proves c && withinType file q.type.text b) = true) ∧
              ((postOutcome file g q d).error?.isNone || (forwards file fuel g q d).isSome) = true
            then some (clauseEvidence d) else none
          | _ => none
        | _, _ => none
      | none => none
    | _, _ => none

/-- Every result of a checked direct return meets the caller's guarantee. -/
theorem forwards_sound {withMatch : Bool} {file : File} (fuel : Nat) {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (hp : f.params = [p]) {bound : Evidence} (ok : forwards file fuel f p c = some bound)
    {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    (inRange : InTypeRange file p.type.text x) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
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
    obtain ⟨⟨preOk, goal⟩, inType⟩ := comparisons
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
          have hs : Models [(p.name.text, some (paramInput file p.type.text f.pre))] [(p.name.text, .number x)] :=
            empty_models.bind _ (by intro i hi; cases hi; exact paramInput_contains hx inRange)
          obtain ⟨n, hn, hlo, hhi⟩ := estimate_sound hs _ hb argEval
          subst_vars
          have ha : Admitted (file.integerStorage q.type.text) g.pre n := by
            refine ⟨Int.le_trans blo hlo, Int.le_trans hhi bhi, ?_⟩
            intro pred hpred
            have hpre : b.evidence.proves pred = true := List.all_eq_true.mp preOk pred hpred
            exact Evidence.proves_sound hpre (Bounds.evidence_contains hlo hhi)
          have hra : InTypeRange file q.type.text n := withinType_sound inType hlo hhi
          rw [← hparams] at body
          obtain ⟨y, hy, hd⟩ : ∃ y, r = .number y ∧ HoldsFor d n y := by
            simp only [Bool.or_eq_true] at checked
            rcases checked with base | next
            · exact postcondition_sound (by simpa using base) hparams ha hra body
            · cases hnext : forwards file fuel g q d with
              | none => simp [hnext] at next
              | some _ =>
                obtain ⟨z, hz, hdz, _⟩ := ih hparams hnext ha hra body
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
theorem postCheck_sound {withMatch : Bool} {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (ok : (postCheck file f p c).error? = none) (hp : f.params = [p])
    {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    (inRange : InTypeRange file p.type.text x) {r : Result}
    (he : SourceEvaluatesBody file withMatch (bindParams f.params [.number x]) f.steps f.returnValue f.result.text r) :
    ∃ y, r = .number y ∧ HoldsFor c x y := by
  unfold postCheck Check.error? at ok
  dsimp only at ok
  split at ok
  · obtain ⟨y, hy, holds, _⟩ := forwards_sound _ hp (by assumption) hx inRange he
    exact ⟨y, hy, holds⟩
  · exact postcondition_sound ok hp hx inRange he

/-- A function with field ranges has its own guarantee check (notebook:
reference/verification, "A field's range"). -/
def postChecks (file : File) (f : FnDecl) : List Check :=
  if usesFieldRanges file f then f.post.map (rangeCheck file f) else
  f.post.flatMap fun c =>
    match c.fields, f.params with
    | some (out, input), _ =>
      [match c.addend with
       | none => fieldPostCheck file f c out input
       | some a => fieldAdditionCheck file f c out input a]
    | none, [p] => [postCheck file f p c]
    | none, _ => [manyCheck file f c]

def postErrors (file : File) (f : FnDecl) : List Error :=
  (postChecks file f).filterMap Check.error?

end Buttermilk.Verification
