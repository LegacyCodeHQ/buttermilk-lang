import Buttermilk.VerificationCheck

namespace Buttermilk.Verification

/-- Subtract a fixed amount from an integer field. Zero also describes a copy
of a field of any type. -/
def subtractFieldValue (amount : Int) : Result → Result
  | .number x => .number (x - amount)
  | value => value

@[simp] theorem subtractFieldValue_zero (value : Result) : subtractFieldValue 0 value = value := by
  cases value <;> simp [subtractFieldValue]

def fieldValueSubtraction (file : File) (ty root input : String) : Value → Option Int
  | .path name [field] =>
    if name.text == root && field.text == input then some 0 else none
  | .binary op left (.number text _) =>
    if file.storedPrimitive ty == "int" && !file.isLong ty &&
        (file.definedOp? ty op.op).isNone &&
        (op.op == .plus || op.op == .minus) && decide (0 ≤ text.toInt!) then
      let shift := if op.op = .plus then -text.toInt! else text.toInt!
      ((fieldValueSubtraction file ty root input left).filter fun offset =>
        decide (0 ≤ shift * offset)).map (· + shift)
    else none
  | _ => none

theorem fieldValueSubtraction_sound {file : File} {withMatch : Bool} {env : Env}
    {outType root : String} {input : Name} {original r : Result} {amount : Int} (v : Value)
    (checked : fieldValueSubtraction file outType root input.text v = some amount)
    (ev : SourceEvaluates file withMatch env v outType r) (bound : env.lookup root = some original) :
    ∃ x, original.project [input] = some x ∧ r = subtractFieldValue amount x := by
  cases v <;> try contradiction
  case path name parts =>
    cases parts with
    | nil => contradiction
    | cons field rest =>
      cases rest with
      | cons => contradiction
      | nil =>
        simp only [fieldValueSubtraction] at checked
        split at checked <;> try contradiction
        rename_i names
        simp only [Bool.and_eq_true, beq_iff_eq] at names
        cases checked
        have nameBound : env.lookup name.text = some original := by simpa [names.1] using bound
        cases ev with
        | param _ lookup projected _ =>
          rw [nameBound] at lookup
          cases lookup
          have result : original.project [input] = some r := by
            cases original <;> simpa [Result.project, names.2] using projected
          exact ⟨r, result, by simp⟩
        | value _ lookup _ _ _ _ => rw [nameBound] at lookup; contradiction
  case binary op left right =>
    cases right <;> try contradiction
    case number digits position =>
      simp only [fieldValueSubtraction] at checked
      split at checked <;> try contradiction
      rename_i arithmetic
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        Option.isNone_iff_eq_none, Bool.or_eq_true, decide_eq_true_eq] at arithmetic
      obtain ⟨⟨⟨⟨stored, narrow⟩, noDefined⟩, operation⟩, _⟩ := arithmetic
      obtain ⟨offset, leftChecked, rfl⟩ := Option.map_eq_some_iff.mp checked
      have leftChecked := (Option.filter_eq_some_iff.mp leftChecked).1
      cases ev with
      | primitive _ _ leftEv rightEv _ =>
        cases rightEv
        obtain ⟨x, projected, equal⟩ := fieldValueSubtraction_sound left leftChecked leftEv bound
        cases x <;> simp [subtractFieldValue] at equal
        rename_i number
        refine ⟨.number number, projected, ?_⟩
        rcases operation with opEq | opEq <;>
          simp [opEq, Op.arithmetic, narrow, subtractFieldValue, *] <;> omega
      | defined found _ _ _ =>
        rw [noDefined] at found
        contradiction
      | unwrapped _ _ missing _ _ _ _ =>
        simp [File.storedPrimitive, missing] at stored
termination_by sizeOf v

private def findFieldTransform (transform : String → Value → Option Int) (out : String) :
    List String → List (Name × Value) → Option Int
  | ty :: types, (n, v) :: rest =>
    if n.text == out then transform ty v
    else findFieldTransform transform out types rest
  | _, _ => none

private theorem findFieldTransform_sound {file : File} {withMatch : Bool} {env : Env}
    {types : List String} {fields : List (Name × Value)} {results : List (String × Result)}
    {out : String} {amount : Int} {transform : String → Value → Option Int}
    {P : Result → Prop}
    (sound : ∀ {ty v r}, transform ty v = some amount →
      SourceEvaluates file withMatch env v ty r → P r)
    (h : findFieldTransform transform out types fields = some amount)
    (ev : SourceEvaluatesFields file withMatch env fields types results) :
    ∃ r, results.lookup out = some r ∧ P r := by
  cases ev with
  | nil => cases types <;> contradiction
  | @cons _ n v fields ty types r results value rest =>
    simp only [findFieldTransform] at h
    split at h
    · rename_i same
      exact ⟨r, by simp [beq_iff_eq.mp same], sound h value⟩
    · rename_i different
      obtain ⟨r, lookup, fact⟩ := findFieldTransform_sound sound h rest
      have different' : (out == n.text) = false := by
        cases h : out == n.text
        · rfl
        · have eq := beq_iff_eq.mp h
          simp [← eq] at different
      exact ⟨r, by simpa only [List.lookup_cons, different'] using lookup, fact⟩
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

private def fieldTransform (file : File) (f : FnDecl) (out root : String)
    (transform : String → Value → Option Int) : Option Int :=
  match f.returnValue with
  | .parts fields _ =>
    if f.steps.all (keepsInput root) then
      findFieldTransform transform out (file.partTypes f.result.text) fields
    else none
  | _ => none

private theorem fieldTransform_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out : Name} {root : String} {original r : Result} {amount : Int}
    {transform : String → Value → Option Int} {P : Result → Prop}
    (sound : ∀ {localEnv ty v value}, localEnv.lookup root = some original →
      transform ty v = some amount → SourceEvaluates file withMatch localEnv v ty value → P value)
    (passed : fieldTransform file f out.text root transform = some amount)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root = some original) :
    ∃ v, r.project [out] = some v ∧ P v := by
  unfold fieldTransform at passed
  split at passed <;> try contradiction
  rename_i fields pos ret
  rw [ret] at ev
  split at passed <;> try contradiction
  rename_i safe
  obtain ⟨_, evaluated, stillBound⟩ := afterLocals safe ev bound
  cases evaluated with
  | parts fieldsEv =>
    obtain ⟨v, hv, fact⟩ := findFieldTransform_sound (sound stillBound) passed fieldsEv
    exact ⟨v, by simpa [Result.project, hv], fact⟩

/-- Recognize a returned field that copies or shifts an input field using
built-in `int` arithmetic. The signed amount is the amount subtracted. -/
def fieldSubtraction (file : File) (f : FnDecl) (out root input : String) : Option Int :=
  fieldTransform file f out root fun ty => fieldValueSubtraction file ty root input

theorem fieldSubtraction_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input : Name} {root : String} {original r : Result} {amount : Int}
    (passed : fieldSubtraction file f out.text root input.text = some amount)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root = some original) :
    ∃ v, r.project [out] = some (subtractFieldValue amount v) ∧ original.project [input] = some v := by
  obtain ⟨_, hv, v, inputValue, rfl⟩ := fieldTransform_sound
    (fun lookup h step => fieldValueSubtraction_sound _ h step lookup) passed ev bound
  exact ⟨v, hv, inputValue⟩

def longValueShift (file : File) (root input ty : String) : Value → Option Int
  | .binary op (.path name [field]) (.number digits _) =>
    if file.storedPrimitive ty == "long" && (file.definedOp? ty op.op).isNone &&
        (op.op == .plus || op.op == .minus) && name.text == root && field.text == input then
      some (if op.op = .plus then -digits.toInt! else digits.toInt!)
    else none
  | _ => none

theorem longValueShift_sound {file : File} {withMatch : Bool} {env : Env}
    {ty root : String} {input : Name} {original value : Result} {v : Value} {amount : Int}
    (bound : env.lookup root = some original)
    (checked : longValueShift file root input.text ty v = some amount)
    (ev : SourceEvaluates file withMatch env v ty value) :
    ∃ x, original.project [input] = some (.number x) ∧ InSignedLong x ∧
      value = .number (wrapInteger true (x - amount)) := by
  cases v <;> try contradiction
  case binary op left right =>
    cases left <;> try contradiction
    case path name parts =>
      cases parts with
      | nil => contradiction
      | cons field rest =>
        cases rest with
        | cons => contradiction
        | nil =>
          cases right <;> try contradiction
          case number digits pos =>
            simp only [longValueShift] at checked
            split at checked <;> try contradiction
            rename_i matched
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at matched
            obtain ⟨⟨⟨⟨storage, builtIn⟩, arithmetic⟩, rootName⟩, fieldName⟩ := matched
            cases checked
            have lookup : env.lookup name.text = some original := by simpa [rootName] using bound
            cases ev with
            | @primitive _ _ _ _ _ t rep a b found stored left right _ =>
              have wide : rep.text = "long" := by
                cases t
                simp_all [File.storedPrimitive]
              have machine := isLong_of_stored found stored wide
              cases right
              cases left with
              | param _ selected projected admitted =>
                rw [lookup] at selected
                cases selected
                have fits : InSignedLong a := by
                  simp only [admitsResult, found, stored, storedNumberAdmitted, wide, bne_self_eq_false,
                    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at admitted
                  exact admitted.2
                refine ⟨_, by cases original <;> simpa [Result.project, fieldName] using projected,
                  fits, ?_⟩
                rcases arithmetic with add | sub
                · simp [add, Op.arithmetic, machine]
                · simp [sub, Op.arithmetic, machine]
              | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
            | defined found _ _ _ => rw [builtIn] at found; contradiction
            | unwrapped _ _ missing _ _ _ _ => simp [File.storedPrimitive, missing] at storage

/-- Recognize a stored long field shifted by a literal, as an amount subtracted. -/
def longFieldShift (file : File) (f : FnDecl) (out root input : String) : Option Int :=
  fieldTransform file f out root (longValueShift file root input)

theorem longFieldShift_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input : Name} {root : String} {original r : Result} {amount : Int}
    (passed : longFieldShift file f out.text root input.text = some amount)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root = some original) :
    ∃ x, original.project [input] = some (.number x) ∧ InSignedLong x ∧
      r.project [out] = some (.number (wrapInteger true (x - amount))) := by
  obtain ⟨_, projected, x, inputValue, fits, rfl⟩ :=
    fieldTransform_sound (fun lookup h step => longValueShift_sound lookup h step) passed ev bound
  exact ⟨x, inputValue, fits, projected⟩

def fieldCopies (file : File) (f : FnDecl) (out root input : String) : Bool :=
  fieldSubtraction file f out root input == some 0

theorem fieldCopies_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input : Name} {root : String} {original r : Result}
    (passed : fieldCopies file f out.text root input.text = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root = some original) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  have checked := beq_iff_eq.mp passed
  simpa using fieldSubtraction_sound checked ev bound

private abbrev CopySearch := FnDecl → Name → Name → Name → Bool

private def calleeCopies (check : CopySearch) (callee : FnDecl) (param : Name) (out input : Name)
    (post : Predicate) : Bool :=
  (post.fields.map (fun (o, i) => (o.text, i.text))) == some (out.text, input.text) &&
    (post.parameter.map (·.text)) == some param.text && post.addend.isNone &&
    check callee out param input

/-- Resolve a returned alias, or inspect the final expression in its local scope. -/
private def copyReturn (file : File) (f : FnDecl) (root : Name) : Option Value :=
  match returnedInitializer file f.result.text f.steps f.returnValue with
  | some v => some v
  | none => if f.steps.all (keepsInput root.text) then some f.returnValue else none

private theorem copyReturn_sound {file : File} {f : FnDecl} {root : Name} {v : Value}
    {withMatch : Bool} {env : Env} {original r : Result}
    (found : copyReturn file f root = some v)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original) :
    ∃ scope : Env, SourceEvaluates file withMatch scope v f.result.text r ∧
      scope.lookup root.text = some original := by
  unfold copyReturn at found
  split at found
  · cases found
    exact ⟨_, returnedInitializer_sound (by assumption) ev, bound⟩
  · split at found <;> try contradiction
    cases found
    exact afterLocals (by assumption) ev bound

/-- Follow the formal parameter named in the guarantee to its actual argument. -/
private def passesInput (file : File) (root param : Name) : List ParamDecl → List Value → Bool
  | p :: ps, arg :: args =>
    if param.text == p.name.text then
      match arg with
      | .path name [] => name.text == root.text && (choiceOf? file p.type.text name.text).isNone
      | _ => false
    else passesInput file root param ps args
  | _, _ => false

private theorem passesInput_sound {file : File} {root param : Name} {params : List ParamDecl}
    {args : List Value} {rs : List Result} {env : Env} {withMatch : Bool} {original : Result}
    (passed : passesInput file root param params args = true)
    (ev : SourceEvaluatesArgs file withMatch env args (params.map (·.type.text)) rs)
    (bound : env.lookup root.text = some original) :
    (bindParams params rs).lookup param.text = some original := by
  induction params generalizing args rs with
  | nil => simp [passesInput] at passed
  | cons p ps ih =>
    cases ev with
    | cons head tail =>
      simp only [passesInput] at passed
      split at passed
      · rename_i same
        split at passed <;> try contradiction
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at passed
        have actual := evaluatedBoundName passed.2 (by simpa [passed.1] using bound) head
        simp [bindParams, List.lookup_cons, same, actual]
      · rename_i different
        simp [bindParams, List.lookup_cons, different, ih passed tail]

/-- A returned call can preserve an input field through a checked callee guarantee. -/
private def forwardedFieldCopies (file : File) (check : CopySearch) (f : FnDecl) (out root input : Name) : Bool :=
  match copyReturn file f root with
  | some (.method (.path receiver []) method _ ty) =>
    receiver.text == root.text && (choiceOf? file ty receiver.text).isNone &&
      match file.fnNamed? (methodKey ty method.text) with
      | some callee =>
        match callee.params with
        | p :: _ => callee.post.any (calleeCopies check callee p.name out input)
        | [] => false
      | none => false
  | some (.call fn args) =>
    match file.fnNamed? fn.text with
    | some callee => callee.post.any fun post =>
      post.parameter.any fun param =>
        passesInput file root param callee.params args &&
          calleeCopies check callee param out input post
    | none => false
  | _ => false

/-- Returning the original record preserves any field of that record. -/
def returnsInput (file : File) (f : FnDecl) (out root input : Name) : Bool :=
  match copyReturn file f root with
  | some (.path name []) =>
    out.text == input.text && name.text == root.text &&
      (choiceOf? file f.result.text name.text).isNone
  | _ => false

private def branchCopies (file : File) (check : CopySearch) (f : FnDecl) (out root input : Name) : Bool :=
  match copyReturn file f root with
  | some (.ifValue _ _ _ _ yes no _) =>
    check { f with steps := yes.steps.getD [], returnValue := yes.result } out root input &&
      check { f with steps := no.steps.getD [], returnValue := no.result } out root input
  | some (.matchValue _ _ arms _) =>
    arms.all fun arm =>
      check { f with steps := arm.steps.getD [], returnValue := arm.result } out root input
  | _ => false

private def checkedFieldCopies (file : File) : Nat → CopySearch
  | 0 => fun f out root input =>
    fieldCopies file f out.text root.text input.text || returnsInput file f out root input
  | fuel + 1 => fun f out root input =>
    fieldCopies file f out.text root.text input.text || returnsInput file f out root input ||
      forwardedFieldCopies file (checkedFieldCopies file fuel) f out root input ||
      branchCopies file (checkedFieldCopies file fuel) f out root input

private def CopySearchSound (file : File) (check : CopySearch) : Prop :=
  ∀ {f withMatch env out input root original r},
    check f out root input = true →
    SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r →
    env.lookup root.text = some original →
    (∃ v, original.project [input] = some v) →
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v

theorem returnsInput_value {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input root : Name} {original r : Result}
    (passed : returnsInput file f out root input = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original) :
    r = original ∧ out.text = input.text := by
  unfold returnsInput at passed
  split at passed <;> try contradiction
  rename_i name origin
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at passed
  obtain ⟨⟨sameField, sameName⟩, noTag⟩ := passed
  obtain ⟨_, evaluated, stillBound⟩ := copyReturn_sound origin ev bound
  have actual := evaluatedBoundName noTag (by simpa [sameName] using stillBound) evaluated
  exact ⟨actual, sameField⟩

theorem returnsInput_sound {file : File} {f : FnDecl} {withMatch : Bool} {env : Env}
    {out input root : Name} {original r : Result}
    (passed : returnsInput file f out root input = true)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text r)
    (bound : env.lookup root.text = some original)
    (present : ∃ v, original.project [input] = some v) :
    ∃ v, r.project [out] = some v ∧ original.project [input] = some v := by
  obtain ⟨actual, sameField⟩ := returnsInput_value passed ev bound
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
  · obtain ⟨_, evaluated, stillBound⟩ := copyReturn_sound (by assumption) ev bound
    simp only [Bool.and_eq_true] at passed
    cases evaluated with
    | ifValue _ _ _ branch =>
      dsimp only at branch
      split at branch
      · exact sound passed.1 branch stillBound present
      · exact sound passed.2 branch stillBound present
  · obtain ⟨_, evaluated, stillBound⟩ := copyReturn_sound (by assumption) ev bound
    cases evaluated with
    | matchLocal _ _ found branch | matchGlobal _ _ _ _ found branch =>
      exact sound (List.all_eq_true.mp passed _ (List.mem_of_find?_eq_some found))
        branch stillBound present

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
  · rename_i receiver fn args ty origin
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at passed
    obtain ⟨⟨receiverName, noTag⟩, validCallee⟩ := passed
    obtain ⟨_, called, stillBound⟩ := copyReturn_sound origin ev bound
    cases called with
    | method lookup nonempty receiverEv argsEv calleeEv =>
      simp only [lookup] at validCallee
      split at validCallee <;> try contradiction
      rename_i p rest params
      obtain ⟨post, _, checked⟩ := List.any_eq_true.mp validCallee
      simp only [calleeCopies, Bool.and_eq_true] at checked
      have copy := checked.2
      have actual := evaluatedBoundName noTag (by simpa [receiverName] using stillBound) receiverEv
      cases actual
      rw [params] at calleeEv
      exact sound copy calleeEv (by simp [bindParams]) present
  · rename_i fn args origin
    obtain ⟨_, called, stillBound⟩ := copyReturn_sound origin ev bound
    cases called with
    | call lookup argsEv calleeEv =>
      simp only [lookup] at passed
      obtain ⟨post, _, checked⟩ := List.any_eq_true.mp passed
      cases h : post.parameter with
      | none => simp [h] at checked
      | some param =>
        simp only [h, Option.any, Bool.and_eq_true, calleeCopies] at checked
        exact sound checked.2.2 calleeEv (passesInput_sound checked.1 argsEv stillBound) present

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

-- A branch consumes one search step just like a call. Count decisions in
-- returned expressions and local initializers so nesting is independent
-- of the number of functions in the file.
mutual
def decisions : Value → Nat
  | .ifValue _ _ _ _ yes no _ =>
    1 + optionalDecisions yes.steps + decisions yes.result +
      optionalDecisions no.steps + decisions no.result
  | .matchValue _ _ arms _ => 1 + armDecisions arms
  | _ => 0

private def armDecisions : List (MatchArm Value) → Nat
  | [] => 0
  | arm :: rest =>
    optionalDecisions arm.steps + decisions arm.result + armDecisions rest

private def optionalDecisions : Option (List Step) → Nat
  | none => 0
  | some steps => localDecisions steps

private def localDecisions : List Step → Nat
  | [] => 0
  | .bind _ _ v :: rest => decisions v + localDecisions rest
  | _ :: rest => localDecisions rest
end

private def copyBudget (file : File) : Nat :=
  file.fns.foldl (fun n f => n + 1 + localDecisions f.steps + decisions f.returnValue) 0

-- Only run on a failed check. A path locates an unproved obligation,
-- not necessarily a reachable counterexample.
private def failingPath (file : File) : Nat → FnDecl → Name → Name → Name → List String
  | 0, _, _, _, _ => []
  | fuel + 1, f, out, root, input =>
    let descend := fun (label : String) (steps : Option (List Step)) (v : Value) =>
      let child := { f with steps := steps.getD [], returnValue := v }
      if checkedFieldCopies file fuel child out root input then none
      else some (label :: failingPath file fuel child out root input)
    match copyReturn file f root with
    | some (.ifValue _ _ _ _ yes no _) =>
      (descend "then" yes.steps yes.result <|> descend "else" no.steps no.result).getD []
    | some (.matchValue subject _ arms _) =>
      (arms.findSome? fun arm =>
        descend s!"{subject.text} = {arm.tag.text}" arm.steps arm.result).getD []
    | _ => []

private def failureLocation (file : File) (f : FnDecl) (c : Predicate) (out input : Name) : String :=
  match c.parameter.map (fun root => failingPath file (copyBudget file) f out root input) with
  | some (first :: rest) => " on path " ++ String.intercalate " → " (first :: rest)
  | _ => ""

def fieldPostCheck (file : File) (f : FnDecl) (c : Predicate) (out input : Name) : Check :=
  let outcome :=
    if c.parameter.any (fun p => checkedFieldCopies file (copyBudget file) f out p input) then
      Outcome.proved { lo := none, hi := none }
    else Outcome.failed {
      id := .K5, position := c.subject.position, found := .text c.subject.text
      message := s!"cannot prove `{describe c}` for `{f.name.text}`{failureLocation file f c out input}"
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
  exact checkedFieldCopies_sound file (copyBudget file) (by assumption) ev bound present

end Buttermilk.Verification
