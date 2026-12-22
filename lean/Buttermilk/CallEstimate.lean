import Buttermilk.Shift

/-! Use a checked exact-change contract at an ordinary unary call. -/
namespace Buttermilk.Verification

/-- A summary table only reports offsets established by execution. -/
def ChangeSound (file : File) (changes : FnDecl → Option Int) : Prop :=
  ∀ {f : FnDecl} {k x : Int} {withMatch : Bool} {r : Result},
    changes f = some k →
    SourceEvaluatesBody file withMatch (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text r → r = .number (x + k)

/-- Return the unary parameter and the exact change of the called function. -/
private def callSummary (changes : FnDecl → Option Int) (file : File) (name : Name) : Option (FnDecl × ParamDecl × Int) := do
  let f ← file.fnNamed? name.text
  let [p] := f.params | none
  let k ← changes f
  return (f, p, k)

private theorem callSummary_spec {changes : FnDecl → Option Int} {file : File} {name : Name} {f : FnDecl} {p : ParamDecl} {k : Int}
    (h : callSummary changes file name = some (f, p, k)) :
    file.fnNamed? name.text = some f ∧ f.params = [p] ∧ changes f = some k := by
  unfold callSummary at h
  cases hf : file.fnNamed? name.text with
  | none => simp [hf] at h
  | some g =>
    simp only [hf, Bind.bind, Option.bind] at h
    split at h <;> try contradiction
    rename_i q hq
    cases hk : changes g with
    | none => simp [hk] at h
    | some n =>
      simp [hk] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hq, hk⟩

/-- Apply a checked change to the bounds of an argument that meets the requirement. -/
private def estimateCallWith (changes : FnDecl → Option Int) (file : File) (scope : Scope) (fields : FieldScope) (ty : String) : Value → Estimate
  | .call name [arg] =>
    match callSummary changes file name with
    | some (f, p, k) =>
      match estimateCallWith changes file scope fields p.type.text arg with
      | .known b =>
        if (f.pre.all b.evidence.proves) &&
            decide (integerMin (file.integerStorage f.result.text) ≤ b.lo + k ∧ b.hi + k ≤ integerMax (file.integerStorage f.result.text)) then
          .known ⟨b.lo + k, b.hi + k⟩
        else .unknown
      | .unknown => .unknown
      | .overflow op rep => .overflow op rep
    | none => .unknown
  | v => estimateIn file scope fields ty v
termination_by v => sizeOf v

private theorem estimateCallWith_sound {changes : FnDecl → Option Int} {file : File} {scope : Scope}
    {fields : FieldScope} {env : Env} {ty : String}
    {withMatch : Bool} (valid : ChangeSound file changes) (model : Models scope env) (hf : FieldModels fields env)
    (v : Value) {b : Bounds} {r : Result}
    (h : estimateCallWith changes file scope fields ty v = .known b) (e : SourceEvaluates file withMatch env v ty r) :
    b.contains r := by
  rw [estimateCallWith.eq_def] at h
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
          obtain ⟨x, hx, hlo, hhi⟩ := estimateCallWith_sound valid model hf arg estimateArg argEval
          subst_vars
          have result := valid change body
          exact ⟨x + k, result, by dsimp; omega, by dsimp; omega⟩
  · exact estimateIn_sound model hf _ h e
termination_by sizeOf v

/-- Retain call bounds through an ordinary function's local bindings. -/
private def estimateCallBodyWith (changes : FnDecl → Option Int) (file : File) (ty : String) (ret : Value)
    (fields : FieldScope) : Scope → List Step → Estimate
  | scope, [] => estimateCallWith changes file scope fields ty ret
  | scope, .bind n t v :: rest =>
    match estimateCallWith changes file scope fields t.text v with
    | .known b => estimateCallBodyWith changes file ty ret (fields.forget n.text) ((n.text, some b) :: scope) rest
    | .overflow op rep => .overflow op rep
    | .unknown => .unknown
  | _, _ => .unknown

private theorem estimateCallBodyWith_sound {changes : FnDecl → Option Int} {file : File} {scope : Scope}
    {fields : FieldScope} {env : Env} {ty : String} {ret : Value}
    {steps : List Step} {withMatch : Bool} {b : Bounds} {r : Result}
    (valid : ChangeSound file changes) (model : Models scope env) (hf : FieldModels fields env)
    (h : estimateCallBodyWith changes file ty ret fields scope steps = .known b)
    (e : SourceEvaluatesBody file withMatch env steps ret ty r) : b.contains r := by
  induction steps generalizing scope fields env with
  | nil =>
    cases e with
    | ret ev => exact estimateCallWith_sound valid model hf ret h ev
  | cons step rest ih =>
    cases e with
    | bind value body =>
      simp only [estimateCallBodyWith] at h
      split at h <;> try contradiction
      exact ih (model.bind _ (by intro k hk; cases hk; exact estimateCallWith_sound valid model hf _ (by assumption) value))
        (hf.bind _ _) h body

private def composedShiftWith (changes : FnDecl → Option Int) (file : File) (ty : String) (scope : ShiftScope) : Value → Option Int
  | .call name [arg] =>
    match callSummary changes file name with
    | some (_, p, k) => (shift file false p.type.text scope arg).map (· + k)
    | none => none
  | v => shift file false ty scope v

private theorem composedShiftWith_sound {changes : FnDecl → Option Int} {file : File} {scope : ShiftScope} {env : Env}
    {ty : String} {withMatch : Bool} (v : Value) {x k : Int} {r : Result}
    (valid : ChangeSound file changes) (model : ShiftModels false scope env x) (h : composedShiftWith changes file ty scope v = some k)
    (e : SourceEvaluates file withMatch env v ty r) : r = .number (x + k) := by
  unfold composedShiftWith at h
  split at h
  · rename_i original name arg
    cases hs : callSummary changes file name with
    | none => simp [hs] at h
    | some summary =>
      obtain ⟨f, p, d⟩ := summary
      obtain ⟨found, params, change⟩ := callSummary_spec hs
      simp only [hs] at h
      cases ha : shift file false p.type.text scope arg with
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
            rw [valid change body]
            congr 1
            simp only [wrapInteger_false]
            omega
  · exact shift_sound _ model h e

private def composedBodyShiftWith (changes : FnDecl → Option Int) (file : File) (ty : String) (ret : Value) : ShiftScope → List Step → Option Int
  | scope, [] => composedShiftWith changes file ty scope ret
  | scope, .bind name t v :: rest =>
    composedBodyShiftWith changes file ty ret ((name.text, composedShiftWith changes file t.text scope v) :: scope) rest
  | _, _ => none

private theorem composedBodyShiftWith_sound {changes : FnDecl → Option Int} {file : File} {ty : String} {ret : Value}
    {scope : ShiftScope} {env : Env} {steps : List Step} {x k : Int} {r : Result} {withMatch : Bool}
    (valid : ChangeSound file changes) (model : ShiftModels false scope env x) (checked : composedBodyShiftWith changes file ty ret scope steps = some k)
    (eval : SourceEvaluatesBody file withMatch env steps ret ty r) : r = .number (x + k) := by
  induction steps generalizing scope env with
  | nil =>
    cases eval with
    | ret e => exact composedShiftWith_sound ret valid model checked e
  | cons step rest ih =>
    cases eval with
    | bind value body =>
      exact ih (model.bind _ (fun _ hv => composedShiftWith_sound _ valid model hv value)) checked body

/-- A reusable equality must match the exact change established by the body,
and the body must have safe bounds over its declared input domain. -/
private def exactChangeWith (changes : FnDecl → Option Int) (file : File) (f : FnDecl) : Option Int := do
  let [p] := f.params | none
  let c ← f.post.find? (fun c => c.comparison == .eq &&
    c.parameter.map (·.text) == some p.name.text && c.subject.text == "result")
  if f.entry then none else
    let k ← composedBodyShiftWith changes file f.result.text f.returnValue [(p.name.text, some 0)] f.steps
    match estimateCallBodyWith changes file f.result.text f.returnValue noFields [(p.name.text, some (input (file.integerStorage p.type.text) f.pre))] f.steps with
    | .known _ => if k = threshold (relativeTarget c) then some k else none
    | _ => none

private theorem exactChangeWith_sound {changes : FnDecl → Option Int} {file : File} {f : FnDecl} {p : ParamDecl} {k x : Int}
    {withMatch : Bool} {r : Result}
    (valid : ChangeSound file changes) (hp : f.params = [p]) (h : exactChangeWith changes file f = some k)
    (eval : SourceEvaluatesBody file withMatch (bindParams f.params [.number x])
      f.steps f.returnValue f.result.text r) : r = .number (x + k) := by
  unfold exactChangeWith at h
  simp only [hp] at h
  cases hc : f.post.find? (fun c => c.comparison == .eq &&
      c.parameter.map (·.text) == some p.name.text && c.subject.text == "result") with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Bind.bind, Option.bind] at h
    split at h <;> try contradiction
    cases hs : composedBodyShiftWith changes file f.result.text f.returnValue [(p.name.text, some 0)] f.steps with
    | none => simp [hs] at h
    | some d =>
      simp only [hs] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      rw [hp] at eval
      have empty : ShiftModels false [] [] x := by simp [ShiftModels]
      exact composedBodyShiftWith_sound valid (empty.bind _ (by intro k hk; cases hk; simp)) hs eval


/-- Each layer checks bodies using summaries from a smaller layer.
The language excludes cycles, so the number of functions bounds call depth. -/
private def changesAt (file : File) : Nat → FnDecl → Option Int
  | 0 => fun _ => none
  | depth + 1 => exactChangeWith (changesAt file depth) file

private theorem changesAt_sound (file : File) (depth : Nat) :
    ChangeSound file (changesAt file depth) := by
  induction depth with
  | zero => intro f k x withMatch r h; contradiction
  | succ depth ih =>
    intro f k x withMatch r h evaluated
    change exactChangeWith (changesAt file depth) file f = some k at h
    cases hp : f.params with
    | nil => simp [exactChangeWith, hp] at h
    | cons p rest =>
      cases rest with
      | nil => exact exactChangeWith_sound ih hp h evaluated
      | cons q rest => simp [exactChangeWith, hp] at h

/-- Estimate a value using the checked summaries of its callees and known field ranges. -/
def estimateCallIn (file : File) (scope : Scope) (fields : FieldScope) (ty : String) (v : Value) : Estimate :=
  estimateCallWith (changesAt file file.fns.length) file scope fields ty v

theorem estimateCallIn_sound {file : File} {scope : Scope} {fields : FieldScope} {env : Env} {ty : String}
    {withMatch : Bool} (model : Models scope env) (hf : FieldModels fields env) (v : Value) {b : Bounds} {r : Result}
    (h : estimateCallIn file scope fields ty v = .known b) (e : SourceEvaluates file withMatch env v ty r) :
    b.contains r :=
  estimateCallWith_sound (changesAt_sound file _) model hf v h e

/-- Estimate a value using the checked summaries of its callees. -/
def estimateCall (file : File) (scope : Scope) (ty : String) (v : Value) : Estimate :=
  estimateCallIn file scope noFields ty v

theorem estimateCall_sound {file : File} {scope : Scope} {env : Env} {ty : String}
    {withMatch : Bool} (model : Models scope env) (v : Value) {b : Bounds} {r : Result}
    (h : estimateCall file scope ty v = .known b) (e : SourceEvaluates file withMatch env v ty r) :
    b.contains r :=
  estimateCallIn_sound model (FieldModels.nil env) v h e

def estimateCallBodyIn (file : File) (ty : String) (ret : Value) (fields : FieldScope) (scope : Scope)
    (steps : List Step) : Estimate :=
  estimateCallBodyWith (changesAt file file.fns.length) file ty ret fields scope steps

theorem estimateCallBodyIn_sound {file : File} {scope : Scope} {fields : FieldScope} {env : Env} {ty : String}
    {ret : Value} {steps : List Step} {withMatch : Bool} {b : Bounds} {r : Result}
    (model : Models scope env) (hf : FieldModels fields env) (h : estimateCallBodyIn file ty ret fields scope steps = .known b)
    (e : SourceEvaluatesBody file withMatch env steps ret ty r) : b.contains r :=
  estimateCallBodyWith_sound (changesAt_sound file _) model hf h e

def estimateCallBody (file : File) (ty : String) (ret : Value) (scope : Scope) (steps : List Step) : Estimate :=
  estimateCallBodyIn file ty ret noFields scope steps

theorem estimateCallBody_sound {file : File} {scope : Scope} {env : Env} {ty : String} {ret : Value}
    {steps : List Step} {withMatch : Bool} {b : Bounds} {r : Result}
    (model : Models scope env) (h : estimateCallBody file ty ret scope steps = .known b)
    (e : SourceEvaluatesBody file withMatch env steps ret ty r) : b.contains r :=
  estimateCallBodyIn_sound model (FieldModels.nil env) h e

def composedBodyShift (file : File) := composedBodyShiftWith (changesAt file file.fns.length) file

theorem composedBodyShift_sound {file : File} {ty : String} {ret : Value}
    {scope : ShiftScope} {env : Env} {steps : List Step} {x k : Int} {r : Result} {withMatch : Bool}
    (model : ShiftModels false scope env x) (checked : composedBodyShift file ty ret scope steps = some k)
    (eval : SourceEvaluatesBody file withMatch env steps ret ty r) : r = .number (x + k) :=
  composedBodyShiftWith_sound (changesAt_sound file _) model checked eval

end Buttermilk.Verification
