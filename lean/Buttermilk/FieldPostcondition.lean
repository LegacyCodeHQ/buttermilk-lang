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

/-- This slice checks a direct record return. -/
def fieldCopies (f : FnDecl) (out root input : String) : Bool :=
  match f.steps, f.returnValue with
  | [], .parts fields _ => copiesField out root input fields
  | _, _ => false

theorem fieldCopies_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input : Name} {root : String} {original r : Result}
    (passed : fieldCopies f out.text root input.text = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root = some original) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  unfold fieldCopies at passed
  split at passed <;> try contradiction
  rename_i fields pos steps ret
  rw [steps, ret] at ev
  cases ev with
  | ret ev =>
    cases ev with
    | parts ev =>
      obtain ⟨v, hv, hi⟩ := copiesField_sound passed ev bound
      exact ⟨v, by simpa [Result.project, hv], hi⟩

private def calleeCopies (callee : FnDecl) (receiver : ParamDecl) (out input : Name)
    (post : Predicate) : Bool :=
  (post.fields.map (fun (o, i) => (o.text, i.text))) == some (out.text, input.text) &&
    (post.parameter.map (·.text)) == some receiver.name.text && post.addend.isNone &&
    fieldCopies callee out.text receiver.name.text input.text

/-- A returned call can preserve the receiver field through a checked callee guarantee. -/
def forwardedFieldCopies (file : File) (f : FnDecl) (out root input : Name) : Bool :=
  match returnedInitializer file f.result.text f.steps f.returnValue with
  | some (.method (.path receiver []) method _ ty) =>
    receiver.text == root.text && (choiceOf? file ty receiver.text).isNone &&
      match file.fnNamed? (methodKey ty method.text) with
      | some callee =>
        match callee.params with
        | p :: _ => callee.post.any (calleeCopies callee p out input)
        | [] => false
      | none => false
  | _ => false

theorem forwardedFieldCopies_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input root : Name} {original r : Result}
    (passed : forwardedFieldCopies file f out root input = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original) :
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
    exact fieldCopies_sound copy calleeEv (by simp [bindParams])

def fieldPostCheck (file : File) (f : FnDecl) (c : Predicate) (out input : Name) : Check :=
  let outcome :=
    if c.parameter.any (fun p => fieldCopies f out.text p.text input.text ||
        forwardedFieldCopies file f out p input) then
      Outcome.proved { lo := none, hi := none }
    else Outcome.failed {
      id := .K5, position := c.subject.position, found := .text c.subject.text
      message := s!"cannot prove `{describe c}` for `{f.name.text}`"
      fix := "copy the named input field or forward a call with the same guarantee" }
  ⟨.ensures, f.name.text, c, c.subject.position, outcome⟩

theorem fieldPostCheck_sound {file : File} {f : FnDecl} {c : Predicate} {out input root : Name}
    {withMatch : Bool} {env : Env} {original r : Result}
    (ok : (fieldPostCheck file f c out input).error? = none) (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  simp only [fieldPostCheck, Check.error?, param, Option.any] at ok
  split at ok <;> try contradiction
  rename_i checked
  simp only [Bool.or_eq_true] at checked
  rcases checked with direct | forwarded
  · exact fieldCopies_sound direct ev bound
  · exact forwardedFieldCopies_sound forwarded ev bound

end Buttermilk.Verification
