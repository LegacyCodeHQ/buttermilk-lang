import Buttermilk.Shift

/-! Use a checked exact-change contract at an ordinary unary call. -/
namespace Buttermilk.Verification

/-- A reusable equality must match the exact change established by the body,
and the body must have safe bounds over its declared input domain. -/
def exactChange (file : File) (f : FnDecl) : Option Int := do
  let [p] := f.params | none
  let c ← f.post
  if f.entry || c.comparison != .eq || c.parameter.map (·.text) != some p.name.text ||
      c.subject.text != "result" then none else
    let k ← bodyShift file f.result.text f.returnValue [(p.name.text, some 0)] f.steps
    match estimateBody file f.result.text f.returnValue [(p.name.text, some (input f.pre))] f.steps with
    | .known _ => if k = threshold (relativeTarget c) then some k else none
    | _ => none

theorem exactChange_sound {file : File} {f : FnDecl} {p : ParamDecl} {k x : Int}
    {withMatch : Bool} {r : Result}
    (hp : f.params = [p]) (h : exactChange file f = some k)
    (eval : SourceEvaluatesBody file withMatch (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text r) : r = .number (x + k) := by
  unfold exactChange at h
  simp only [hp] at h
  cases hc : f.post with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Bind.bind, Option.bind] at h
    split at h <;> try contradiction
    cases hs : bodyShift file f.result.text f.returnValue [(p.name.text, some 0)] f.steps with
    | none => simp [hs] at h
    | some d =>
      simp only [hs] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      rw [hp] at eval
      have empty : ShiftModels [] [] x := by simp [ShiftModels]
      exact bodyShift_sound (empty.bind _ (by intro k hk; cases hk; simp)) hs eval

/-- Return the unary parameter and the exact change of the called function. -/
def callSummary (file : File) (name : Name) : Option (FnDecl × ParamDecl × Int) := do
  let f ← file.fnNamed? name.text
  let [p] := f.params | none
  let k ← exactChange file f
  return (f, p, k)

theorem callSummary_spec {file : File} {name : Name} {f : FnDecl} {p : ParamDecl} {k : Int}
    (h : callSummary file name = some (f, p, k)) :
    file.fnNamed? name.text = some f ∧ f.params = [p] ∧ exactChange file f = some k := by
  unfold callSummary at h
  cases hf : file.fnNamed? name.text with
  | none => simp [hf] at h
  | some g =>
    simp only [hf, Bind.bind, Option.bind] at h
    split at h <;> try contradiction
    rename_i q hq
    cases hk : exactChange file g with
    | none => simp [hk] at h
    | some n =>
      simp [hk] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hq, hk⟩

/-- Apply a checked change to the bounds of an argument that meets the requirement. -/
def estimateCall (file : File) (scope : Scope) (ty : String) : Value → Estimate
  | .call name [arg] =>
    match callSummary file name with
    | some (f, p, k) =>
      match estimate file scope p.type.text arg with
      | .known b =>
        if (f.pre.all b.evidence.proves) &&
            decide (intMin ≤ b.lo + k ∧ b.hi + k ≤ intMax) then
          .known ⟨b.lo + k, b.hi + k⟩
        else .unknown
      | .unknown => .unknown
      | .overflow pos => .overflow pos
    | none => .unknown
  | v => estimate file scope ty v

theorem estimateCall_sound {file : File} {scope : Scope} {env : Env} {ty : String}
    {withMatch : Bool} (model : Models scope env) (v : Value) {b : Bounds} {r : Result}
    (h : estimateCall file scope ty v = .known b) (e : SourceEvaluates file withMatch env v ty r) :
    b.contains r := by
  unfold estimateCall at h
  split at h
  · rename_i original name arg
    split at h <;> try contradiction
    rename_i f p k summary
    obtain ⟨found, params, change⟩ := callSummary_spec summary
    split at h <;> try contradiction
    · rename_i bounds estimateArg
      split at h <;> try contradiction
      cases h
      cases e with
      | call named args body =>
        rw [found] at named
        cases named
        rw [params] at args
        cases args with
        | cons argEval rest =>
          cases rest
          obtain ⟨x, hx, hlo, hhi⟩ := estimate_sound model arg estimateArg argEval
          subst_vars
          have result := exactChange_sound params change body
          exact ⟨x + k, result, by dsimp; omega, by dsimp; omega⟩
  · exact estimate_sound model _ h e

/-- Retain call bounds through an ordinary function's local bindings. -/
def estimateCallBody (file : File) (ty : String) (ret : Value) : Scope → List Step → Estimate
  | scope, [] => estimateCall file scope ty ret
  | scope, .bind n t v :: rest =>
    match estimateCall file scope t.text v with
    | .known b => estimateCallBody file ty ret ((n.text, some b) :: scope) rest
    | .overflow p => .overflow p
    | .unknown => .unknown
  | _, _ => .unknown

theorem estimateCallBody_sound {file : File} {scope : Scope} {env : Env} {ty : String} {ret : Value}
    {steps : List Step} {withMatch : Bool} {b : Bounds} {r : Result}
    (model : Models scope env) (h : estimateCallBody file ty ret scope steps = .known b)
    (e : SourceEvaluatesBody file withMatch env steps ret ty r) : b.contains r := by
  induction steps generalizing scope env with
  | nil =>
    cases e with
    | ret ev => exact estimateCall_sound model ret h ev
  | cons step rest ih =>
    cases e with
    | bind value body =>
      simp only [estimateCallBody] at h
      split at h <;> try contradiction
      exact ih (model.bind _ (by intro k hk; cases hk; exact estimateCall_sound model _ (by assumption) value)) h body

def composedShift (file : File) (ty : String) (scope : ShiftScope) : Value → Option Int
  | .call name [arg] =>
    match callSummary file name with
    | some (_, p, k) => (shift file p.type.text scope arg).map (· + k)
    | none => none
  | v => shift file ty scope v

theorem composedShift_sound {file : File} {scope : ShiftScope} {env : Env}
    {ty : String} {withMatch : Bool} (v : Value) {x k : Int} {r : Result}
    (model : ShiftModels scope env x) (h : composedShift file ty scope v = some k)
    (e : SourceEvaluates file withMatch env v ty r) : r = .number (x + k) := by
  unfold composedShift at h
  split at h
  · rename_i original name arg
    cases hs : callSummary file name with
    | none => simp [hs] at h
    | some summary =>
      obtain ⟨f, p, d⟩ := summary
      obtain ⟨found, params, change⟩ := callSummary_spec hs
      simp only [hs] at h
      cases ha : shift file p.type.text scope arg with
      | none => simp [ha] at h
      | some a =>
        simp [ha] at h
        subst k
        cases e with
        | call named args body =>
          rw [found] at named
          cases named
          rw [params] at args
          cases args with
          | cons argEval rest =>
            cases rest
            have argResult := shift_sound arg model ha argEval
            subst_vars
            rw [exactChange_sound params change body]
            congr 1
            omega
  · exact shift_sound _ model h e

def composedBodyShift (file : File) (ty : String) (ret : Value) : ShiftScope → List Step → Option Int
  | scope, [] => composedShift file ty scope ret
  | scope, .bind name t v :: rest =>
    composedBodyShift file ty ret ((name.text, composedShift file t.text scope v) :: scope) rest
  | _, _ => none

theorem composedBodyShift_sound {file : File} {ty : String} {ret : Value}
    {scope : ShiftScope} {env : Env} {steps : List Step} {x k : Int} {r : Result} {withMatch : Bool}
    (model : ShiftModels scope env x) (checked : composedBodyShift file ty ret scope steps = some k)
    (eval : SourceEvaluatesBody file withMatch env steps ret ty r) : r = .number (x + k) := by
  induction steps generalizing scope env with
  | nil =>
    cases eval with
    | ret e => exact composedShift_sound ret model checked e
  | cons step rest ih =>
    cases eval with
    | bind value body =>
      exact ih (model.bind _ (fun _ hv => composedShift_sound _ model hv value)) checked body

end Buttermilk.Verification
