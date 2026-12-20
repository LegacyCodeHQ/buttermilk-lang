import Buttermilk.VerificationCheck

namespace Buttermilk.Verification

/-- Find the returned field and check that it copies the requested input field. -/
def copiesField (out root input : String) : List (Name × Value) → Bool
  | [] => false
  | (n, v) :: rest =>
    if n.text == out then
      match v with
      | .path name [field] => name.text == root && field.text == input
      | _ => false
    else copiesField out root input rest

theorem copiesField_sound {file : File} {withMatch : Bool} {env : Env} {types : List String}
    {fields : List (Name × Value)} {results : List (String × Result)}
    {out root : String} {input : Name} {original : Result}
    (h : copiesField out root input.text fields = true)
    (ev : SourceEvaluatesFields file withMatch env fields types results)
    (bound : env.lookup root = some original) :
    ∃ r, results.lookup out = some r ∧ original.project [input] = some r := by
  cases ev with
  | nil => contradiction
  | @cons _ n v fields ty types r results value rest =>
    simp only [copiesField] at h
    split at h
    · rename_i same
      have hn : n.text = out := beq_iff_eq.mp same
      split at h <;> try contradiction
      rename_i name field
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have nameBound : env.lookup name.text = some original := by simpa [h.1] using bound
      cases value with
      | param _ lookup projected _ =>
        rw [nameBound] at lookup
        cases lookup
        have projection : original.project [input] = some r := by
          cases original <;> simpa [Result.project, h.2] using projected
        exact ⟨r, by simp [hn], projection⟩
      | value _ lookup _ _ _ _ => rw [nameBound] at lookup; contradiction
    · rename_i different
      obtain ⟨r, lookup, projected⟩ := copiesField_sound h rest bound
      have different' : (out == n.text) = false := by
        cases h : out == n.text
        · rfl
        · have eq := beq_iff_eq.mp h
          simp [← eq] at different
      exact ⟨r, by simpa only [List.lookup_cons, different'] using lookup, projected⟩
termination_by fields.length

/-- Pure local calculations must leave the input name bound to its original value. -/
private def keepsInput (root : String) : Step → Bool
  | .bind name _ _ => root != name.text
  | _ => false

private theorem afterLocals {file : File} {withMatch : Bool} {env : Env}
    {steps : List Step} {ret : Value} {ty root : String} {original r : Result}
    (safe : steps.all (keepsInput root) = true)
    (ev : SourceEvaluatesBody file withMatch env steps ret ty r)
    (bound : env.lookup root = some original) :
    ∃ finalEnv : Env, SourceEvaluates file withMatch finalEnv ret ty r ∧
      finalEnv.lookup root = some original := by
  cases ev with
  | ret evaluated => exact ⟨_, evaluated, bound⟩
  | bind _ tail =>
    simp only [List.all_cons, Bool.and_eq_true, keepsInput, bne_iff_ne] at safe
    exact afterLocals safe.2 tail (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr safe.1, bound])
termination_by steps.length

/-- A returned record can copy the input even after computing unrelated locals. -/
def fieldCopies (f : FnDecl) (out root input : String) : Bool :=
  match f.returnValue with
  | .parts fields _ => f.steps.all (keepsInput root) && copiesField out root input fields
  | _ => false

theorem fieldCopies_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input : Name} {root : String} {original r : Result}
    (passed : fieldCopies f out.text root input.text = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root = some original) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  unfold fieldCopies at passed
  split at passed <;> try contradiction
  rename_i fields pos ret
  rw [ret] at ev
  simp only [Bool.and_eq_true] at passed
  obtain ⟨safe, copied⟩ := passed
  obtain ⟨_, evaluated, stillBound⟩ := afterLocals safe ev bound
  cases evaluated with
  | parts fieldsEv =>
    obtain ⟨v, hv, hi⟩ := copiesField_sound copied fieldsEv stillBound
    exact ⟨v, by simpa [Result.project, hv], hi⟩

private abbrev CopySearch := FnDecl → Name → Name → Name → Bool

private def calleeCopies (check : CopySearch) (callee : FnDecl) (receiver : ParamDecl) (out input : Name)
    (post : Predicate) : Bool :=
  (post.fields.map (fun (o, i) => (o.text, i.text))) == some (out.text, input.text) &&
    (post.parameter.map (·.text)) == some receiver.name.text && post.addend.isNone &&
    check callee out receiver.name input

/-- A returned call can preserve the receiver field through a checked callee guarantee. -/
private def forwardedFieldCopies (file : File) (check : CopySearch) (f : FnDecl) (out root input : Name) : Bool :=
  match returnedInitializer file f.result.text f.steps f.returnValue with
  | some (.method (.path receiver []) method _ ty) =>
    receiver.text == root.text && (choiceOf? file ty receiver.text).isNone &&
      match file.fnNamed? (methodKey ty method.text) with
      | some callee =>
        match callee.params with
        | p :: _ => callee.post.any (calleeCopies check callee p out input)
        | [] => false
      | none => false
  | _ => false

/-- Returning the original record preserves any field of that record. -/
def returnsInput (file : File) (f : FnDecl) (out root input : Name) : Bool :=
  match returnedInitializer file f.result.text f.steps f.returnValue with
  | some (.path name []) =>
    out.text == input.text && name.text == root.text &&
      (choiceOf? file f.result.text name.text).isNone
  | _ => false

private def branchCopies (file : File) (check : CopySearch) (f : FnDecl) (out root input : Name) : Bool :=
  match returnedInitializer file f.result.text f.steps f.returnValue with
  | some (.ifValue _ _ _ _ yes no _) =>
    check { f with steps := yes.steps.getD [], returnValue := yes.result } out root input &&
      check { f with steps := no.steps.getD [], returnValue := no.result } out root input
  | _ => false

private def checkedFieldCopies (file : File) : Nat → CopySearch
  | 0 => fun f out root input =>
    fieldCopies f out.text root.text input.text || returnsInput file f out root input
  | fuel + 1 => fun f out root input =>
    fieldCopies f out.text root.text input.text || returnsInput file f out root input ||
      forwardedFieldCopies file (checkedFieldCopies file fuel) f out root input ||
      branchCopies file (checkedFieldCopies file fuel) f out root input

private def CopySearchSound (file : File) (check : CopySearch) : Prop :=
  ∀ {f withMatch env out input root original r},
    check f out root input = true →
    SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r →
    env.lookup root.text = some original →
    (∃ v, original.project [input] = some v) →
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v

theorem returnsInput_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input root : Name} {original r : Result}
    (passed : returnsInput file f out root input = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original)
    (present : ∃ v, original.project [input] = some v) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  unfold returnsInput at passed
  split at passed <;> try contradiction
  rename_i name origin
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at passed
  obtain ⟨⟨sameField, sameName⟩, noTag⟩ := passed
  have actual := evaluatedBoundName noTag (by simpa [sameName] using bound)
    (returnedInitializer_sound origin ev)
  cases actual
  obtain ⟨v, projected⟩ := present
  refine ⟨v, ?_, projected⟩
  cases original <;> simpa [Result.project, sameField] using projected

private theorem branchCopies_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input root : Name} {original r : Result}
    {check : CopySearch} (sound : CopySearchSound file check)
    (passed : branchCopies file check f out root input = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original)
    (present : ∃ v, original.project [input] = some v) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  unfold branchCopies at passed
  split at passed <;> try contradiction
  have evaluated := returnedInitializer_sound (by assumption) ev
  simp only [Bool.and_eq_true] at passed
  cases evaluated with
  | ifValue _ _ _ branch =>
    dsimp only at branch
    split at branch
    · exact sound passed.1 branch bound present
    · exact sound passed.2 branch bound present

private theorem forwardedFieldCopies_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input root : Name} {original r : Result}
    {check : CopySearch} (sound : CopySearchSound file check)
    (passed : forwardedFieldCopies file check f out root input = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original)
    (present : ∃ v, original.project [input] = some v) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  unfold forwardedFieldCopies at passed
  split at passed <;> try contradiction
  rename_i receiver fn args ty origin
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at passed
  obtain ⟨⟨receiverName, noTag⟩, validCallee⟩ := passed
  have called := returnedInitializer_sound origin ev
  cases called with
  | method lookup nonempty receiverEv argsEv calleeEv =>
    simp only [lookup] at validCallee
    split at validCallee <;> try contradiction
    rename_i p rest params
    obtain ⟨post, _, checked⟩ := List.any_eq_true.mp validCallee
    simp only [calleeCopies, Bool.and_eq_true] at checked
    have copy := checked.2
    have actual := evaluatedBoundName noTag (by simpa [receiverName] using bound) receiverEv
    cases actual
    rw [params] at calleeEv
    exact sound copy calleeEv (by simp [bindParams]) present

private theorem checkedFieldCopies_sound (file : File) (fuel : Nat) :
    CopySearchSound file (checkedFieldCopies file fuel) := by
  induction fuel with
  | zero =>
    intro f withMatch env out input root original r passed ev bound present
    simp only [checkedFieldCopies, Bool.or_eq_true] at passed
    rcases passed with direct | identity
    · exact fieldCopies_sound direct ev bound
    · exact returnsInput_sound identity ev bound present
  | succ fuel ih =>
    intro f withMatch env out input root original r passed ev bound present
    simp only [checkedFieldCopies, Bool.or_eq_true] at passed
    rcases passed with ((direct | identity) | forwarded) | conditional
    · exact fieldCopies_sound direct ev bound
    · exact returnsInput_sound identity ev bound present
    · exact forwardedFieldCopies_sound ih forwarded ev bound present
    · exact branchCopies_sound ih conditional ev bound present

def fieldPostCheck (file : File) (f : FnDecl) (c : Predicate) (out input : Name) : Check :=
  let outcome :=
    if c.parameter.any (fun p => checkedFieldCopies file file.fns.length f out p input) then
      Outcome.proved { lo := none, hi := none }
    else Outcome.failed {
      id := .K5, position := c.subject.position, found := .text c.subject.text
      message := s!"cannot prove `{describe c}` for `{f.name.text}`"
      fix := "preserve the named input field on every return path" }
  ⟨.ensures, f.name.text, c, c.subject.position, outcome⟩

theorem fieldPostCheck_sound {file : File} {f : FnDecl} {c : Predicate} {out input root : Name}
    {withMatch : Bool} {env : Env} {original r : Result}
    (ok : (fieldPostCheck file f c out input).error? = none) (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original)
    (present : ∃ v, original.project [input] = some v) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  simp only [fieldPostCheck, Check.error?, param, Option.any] at ok
  split at ok <;> try contradiction
  exact checkedFieldCopies_sound file file.fns.length (by assumption) ev bound present

end Buttermilk.Verification
