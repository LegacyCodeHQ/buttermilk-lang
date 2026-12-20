import Buttermilk.Estimate
import Buttermilk.FieldPostcondition

namespace Buttermilk.Verification

/-- Look up a record initializer together with the type at which it evaluates. -/
def fieldInitializer (name : String) : List (Name × Value) → List String → Option (String × Value)
  | (field, value) :: rest, ty :: types =>
    if field.text == name then some (ty, value) else fieldInitializer name rest types
  | _, _ => none

theorem fieldInitializer_sound {file : File} {withMatch : Bool} {env : Env}
    {fields : List (Name × Value)} {types : List String} {results : List (String × Result)}
    {out ty : String} {v : Value}
    (h : fieldInitializer out fields types = some (ty, v))
    (ev : SourceEvaluatesFields file withMatch env fields types results) :
    ∃ r, results.lookup out = some r ∧ SourceEvaluates file withMatch env v ty r := by
  cases ev with
  | nil => contradiction
  | @cons _ n value rest actualType ts r rs val tail =>
    simp only [fieldInitializer] at h
    split at h
    · rename_i same
      cases h
      have hn := beq_iff_eq.mp same
      exact ⟨r, by simp [hn], val⟩
    · rename_i different
      obtain ⟨x, lookup, result⟩ := fieldInitializer_sound h tail
      have ne : (out == n.text) = false := by
        cases h : out == n.text
        · rfl
        · have eq := beq_iff_eq.mp h
          simp [← eq] at different
      exact ⟨x, by simpa only [List.lookup_cons, ne] using lookup, result⟩
termination_by fields.length

def matchesPath (root : String) (parts : List String) : Value → Bool
  | .path n path => n.text == root && path.map (·.text) == parts
  | _ => false

theorem matchesField_sound {file : File} {withMatch : Bool} {env : Env} {ty root : String}
    {field : Name} {v : Value} {r original wanted : Result}
    (h : matchesPath root [field.text] v = true)
    (ev : SourceEvaluates file withMatch env v ty r)
    (bound : env.lookup root = some original) (projected : original.project [field] = some wanted) :
    r = wanted := by
  cases v <;> try simp [matchesPath] at h
  case path head parts =>
    cases parts with
    | nil => simp [matchesPath] at h
    | cons first rest =>
      cases rest with
      | cons next rest => simp [matchesPath] at h
      | nil =>
        simp [matchesPath] at h
        have actual : env.lookup head.text = some original := by simpa [h.1] using bound
        cases ev with
        | param _ lookup value _ =>
          rw [actual] at lookup
          cases lookup
          have same : original.project [field] = some r := by
            cases original <;> simpa [Result.project, h.2] using value
          rw [projected] at same
          exact (Option.some.inj same).symm
        | value _ lookup _ _ _ _ => rw [actual] at lookup; contradiction

def matchesAddend (file : File) (ty : String) (a : FieldAddend) (v : Value) : Bool :=
  match a, v with
  | .literal n, .number text _ => text.toInt! == n.text.toInt!
  | .parameter n, .path root [] => root.text == n.text && (choiceOf? file ty root.text).isNone
  | _, _ => false

def addendValue (env : Env) : FieldAddend → Option Result
  | .literal n => some (.number n.text.toInt!)
  | .parameter n => env.lookup n.text

theorem matchesAddend_sound {file : File} {withMatch : Bool} {env : Env} {ty : String}
    {a : FieldAddend} {v : Value} {r : Result}
    (h : matchesAddend file ty a v = true) (ev : SourceEvaluates file withMatch env v ty r)
    {n : Int} (value : addendValue env a = some (.number n)) : r = .number n := by
  cases a with
  | literal name =>
    cases ev <;> simp_all [matchesAddend, addendValue]
  | parameter name =>
    cases v <;> try simp [matchesAddend] at h
    case path head parts =>
      cases parts with
      | cons p rest => simp [matchesAddend] at h
      | nil =>
        simp [matchesAddend, addendValue] at h value
        have actual : env.lookup head.text = some (.number n) := by simpa [h.1] using value
        cases ev with
        | tagAlone tag => rw [h.2] at tag; contradiction
        | param _ lookup projected _ =>
          rw [actual] at lookup
          cases lookup
          simpa [Result.project] using projected.symm
        | value _ lookup _ _ _ _ => rw [actual] at lookup; contradiction

/-- Recognize the exact expression of the field clause. -/
def matchingSum (file : File) (ty root field : String) (a : FieldAddend) : Value → Option OpSym
  | .binary op left right =>
    if op.op == .plus && (file.definedOp? ty .plus).isNone &&
      matchesPath root [field] left && matchesAddend file ty a right then some op else none
  | _ => none

def integerBounds (representation : String) : Bounds :=
  ⟨integerMin representation, integerMax representation⟩

def addendBounds (representation : String) : FieldAddend → Bounds
  | .literal n => ⟨n.text.toInt!, n.text.toInt!⟩
  | .parameter _ => integerBounds representation

/-- A direct requirement on the addend bounds it before any addition. -/
def matchesAddendRequirement (a : FieldAddend) (c : Predicate) : Bool :=
  match a with
  | .literal _ => false
  | .parameter name => c.sumField.isNone && c.subject.text == name.text

def requiredAddendBounds (representation : String) (a : FieldAddend) (pre : List Predicate) : Bounds :=
  match a with
  | .literal _ => addendBounds representation a
  | .parameter _ => input representation (pre.filter (matchesAddendRequirement a))

theorem requiredAddendBounds_sound {representation : String} {a : FieldAddend}
    {pre : List Predicate} {y : Int}
    (bounds : (addendBounds representation a).contains (.number y))
    (admitted : ∀ c ∈ pre, matchesAddendRequirement a c = true → Holds c y) :
    (requiredAddendBounds representation a pre).contains (.number y) := by
  cases a with
  | literal _ => exact bounds
  | parameter name =>
    obtain ⟨value, eq, lo, hi⟩ := bounds
    cases Result.number.inj eq
    exact input_contains ⟨lo, hi, fun c hc =>
      admitted c (List.mem_filter.mp hc).1 (List.mem_filter.mp hc).2⟩

/-- Match only a requirement on the same two operands as this guarantee. -/
def matchesSumRequirement (root field : Name) (a : FieldAddend) (c : Predicate) : Bool :=
  c.subject.text == root.text &&
    (c.sumField.map (·.text)) == some field.text &&
    (match a, c.addend with
     | .parameter p, some (.parameter q) => p.text == q.text
     | _, _ => false)

/-- Check that the sum, without wrapping, fits the integer representation. -/
def sumFits (file : File) (ty : String) (b : Bounds) : Bool :=
  decide ((if file.isLong ty then longMin else intMin) ≤ b.lo ∧
    b.hi ≤ (if file.isLong ty then longMax else intMax))

/-- Intersect bounds on the sum itself, initially allowing all sums of the operands. -/
def sumBounds (file : File) (ty : String) (right : Bounds) (requirements : List Predicate) : Bounds :=
  let left := integerBounds (file.integerStorage ty)
  requirements.foldl (fun b c =>
    let e := clauseEvidence c
    ⟨max b.lo (e.lo.getD b.lo), min b.hi (e.hi.getD b.hi)⟩)
    ⟨left.lo + right.lo, left.hi + right.hi⟩

theorem sumBounds_contain (initial : Bounds) (requirements : List Predicate) (x : Int)
    (lo : initial.lo ≤ x) (hi : x ≤ initial.hi)
    (admitted : ∀ c ∈ requirements, Holds c x) :
    let b := requirements.foldl (fun b c =>
      let e := clauseEvidence c
      ⟨max b.lo (e.lo.getD b.lo), min b.hi (e.hi.getD b.hi)⟩) initial
    b.lo ≤ x ∧ x ≤ b.hi := by
  induction requirements generalizing initial with
  | nil => exact ⟨lo, hi⟩
  | cons c rest ih =>
    have hc := (clauseEvidence_iff c x).mpr (admitted c (by simp))
    apply ih
    · cases h : (clauseEvidence c).lo with
      | none => simpa [h] using lo
      | some n =>
        have := hc.1 n h
        simp [h]
        omega
    · cases h : (clauseEvidence c).hi with
      | none => simpa [h] using hi
      | some n =>
        have := hc.2.1 n h
        simp [h]
        omega
    · exact fun d hd => admitted d (List.mem_cons_of_mem _ hd)

/-- This proof checks the actual primitive operation and its representable range. -/
theorem matchingSum_sound {file : File} {ty root : String} {field : Name}
    {a : FieldAddend} {v : Value} {op : OpSym} {env : Env} {withMatch : Bool} {r original : Result}
    {x y : Int}
    (matched : matchingSum file ty root field.text a v = some op)
    (ev : SourceEvaluates file withMatch env v ty r)
    (source : env.lookup root = some original) (left : original.project [field] = some (.number x))
    (right : addendValue env a = some (.number y))
    (lo : (if file.isLong ty then longMin else intMin) ≤ x + y)
    (hi : x + y ≤ (if file.isLong ty then longMax else intMax)) :
    r = .number (x + y) := by
  cases ev <;> try simp [matchingSum] at matched
  case primitive =>
    obtain ⟨⟨⟨⟨plus, _⟩, lp⟩, rp⟩, rfl⟩ := matched
    have hl := matchesField_sound (field := field) lp (by assumption) source left
    have hr := matchesAddend_sound rp (by assumption) right
    cases hl
    cases hr
    simp only [Op.arithmetic, plus]
    rw [wrapInteger_exact _ _ lo hi]
  case defined =>
    obtain ⟨⟨⟨⟨plus, noDefinition⟩, _⟩, _⟩, rfl⟩ := matched
    simp_all
  case unwrapped =>
    obtain ⟨⟨⟨⟨plus, _⟩, lp⟩, rp⟩, rfl⟩ := matched
    have hl := matchesField_sound (field := field) lp (by assumption) source left
    have hr := matchesAddend_sound rp (by assumption) right
    cases hl
    cases hr
    simp only [Op.arithmetic, plus]
    rw [wrapInteger_exact _ _ lo hi]


def fieldAddition (file : File) (f : FnDecl) (c : Predicate) (out input : Name)
    (a : FieldAddend) : Option (String × OpSym) := do
  let root ← c.parameter
  let ([], .parts fields _) := (f.steps, f.returnValue) | none
  let (ty, value) ← fieldInitializer out.text fields (file.partTypes f.result.text)
  let op ← matchingSum file ty root.text input.text a value
  return (ty, op)

private def guaranteedSumBounds (file : File) (f : FnDecl) (c : Predicate) (input : Name)
    (a : FieldAddend) (ty : String) : Bounds :=
  let requirements := f.pre.filter fun pre =>
    c.parameter.any fun root => matchesSumRequirement root input a pre
  let right := requiredAddendBounds (file.integerStorage ty) a f.pre
  sumBounds file ty right requirements

private abbrev AdditionSearch := FnDecl → Predicate → Name → Name → FieldAddend → Option (String × OpSym)

private def forwardedCalleeAddition (file : File) (check : AdditionSearch) (callee : FnDecl) (p q : ParamDecl) (out input : Name)
    (post : Predicate) : Option (String × OpSym) := do
  let some (calleeOut, calleeInput) := post.fields | none
  let some root := post.parameter | none
  let some (.parameter arg) := post.addend | none
  if calleeOut.text != out.text || calleeInput.text != input.text ||
      root.text != p.name.text || arg.text != q.name.text then none else do
    let a := FieldAddend.parameter q.name
    let (ty, op) ← check callee post out input a
    if sumFits file ty (guaranteedSumBounds file callee post input a ty) then some (ty, op) else none

/-- A returned method call may carry the same field sum through its own guarantee. -/
private def forwardedFieldAddition (file : File) (check : AdditionSearch) (f : FnDecl) (c : Predicate) (out input : Name)
    (a : FieldAddend) : Option (String × OpSym) := do
  let some root := c.parameter | none
  let some (.method (.path receiver []) method [arg] receiverType) :=
    returnedInitializer file f.result.text f.steps f.returnValue | none
  if receiver.text != root.text || (choiceOf? file receiverType receiver.text).isSome then none else do
    let callee ← file.fnNamed? (methodKey receiverType method.text)
    let [p, q] := callee.params | none
    if p.name.text == q.name.text || !(matchesAddend file q.type.text a arg) then none
    else callee.post.findSome? (forwardedCalleeAddition file check callee p q out input)

private def checkedFieldAdditionAt (file : File) : Nat → AdditionSearch
  | 0 => fieldAddition file
  | fuel + 1 => fun f c out input a =>
    (fieldAddition file f c out input a).orElse fun _ =>
      forwardedFieldAddition file (checkedFieldAdditionAt file fuel) f c out input a

def checkedFieldAddition (file : File) (f : FnDecl) (c : Predicate) (out input : Name)
    (a : FieldAddend) : Option (String × OpSym) :=
  checkedFieldAdditionAt file file.fns.length f c out input a

/-- A nonnegative addend is exactly zero on the returning-input path of this conditional. -/
private def conditionalFieldAddition (file : File) (f : FnDecl) (c : Predicate) (out input : Name)
    (a : FieldAddend) : Option (String × OpSym) := do
  let some root := c.parameter | none
  let some (.ifValue cmp lhs (.number zero _) operandType yes no _) :=
    returnedInitializer file f.result.text f.steps f.returnValue | none
  if cmp.op == .lessEqual && zero.toInt! == 0 && matchesAddend file operandType a lhs &&
      returnsInput file { f with steps := yes.steps.getD [], returnValue := yes.result } out root input then do
    let (ty, op) ← checkedFieldAddition file
      { f with steps := no.steps.getD [], returnValue := no.result } c out input a
    if 0 ≤ (requiredAddendBounds (file.integerStorage ty) a f.pre).lo then some (ty, op) else none
  else none

def postFieldAddition (file : File) (f : FnDecl) (c : Predicate) (out input : Name)
    (a : FieldAddend) : Option (String × OpSym) :=
  (checkedFieldAddition file f c out input a).orElse fun _ => conditionalFieldAddition file f c out input a

def fieldAdditionCheck (file : File) (f : FnDecl) (c : Predicate) (out input : Name)
    (a : FieldAddend) : Check :=
  let outcome := match postFieldAddition file f c out input a with
    | none => Outcome.failed {
        id := .K5, position := c.subject.position, found := .text c.subject.text
        message := s!"cannot prove `{describe c}` for `{f.name.text}`"
        fix := "return the stated sum or forward a call with the same guarantee" }
    | some (ty, op) =>
      let b := guaranteedSumBounds file f c input a ty
      if sumFits file ty b then .proved b.evidence
      else .failed {
          id := .K6, position := op.position, found := .text "+"
          message := s!"addition for `{describe c}` may exceed the range of `{file.integerStorage ty}`"
          fix := "the addition must fit for every admitted input" }
  ⟨.ensures, f.name.text, c, c.subject.position, outcome⟩

/-- When the operands fit, the checked field expression returns their mathematical sum. -/
theorem fieldAddition_exact {file : File} {f : FnDecl} {c : Predicate}
    {out input root : Name} {a : FieldAddend} {withMatch : Bool}
    {env : Env} {original returned : Result} {x y : Int} {ty : String} {op : OpSym}
    (selected : fieldAddition file f c out input a = some (ty, op))
    (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text returned)
    (source : env.lookup root.text = some original)
    (left : original.project [input] = some (.number x))
    (right : addendValue env a = some (.number y))
    (lo : (if file.isLong ty then longMin else intMin) ≤ x + y)
    (hi : x + y ≤ (if file.isLong ty then longMax else intMax)) :
    returned.project [out] = some (.number (x + y)) := by
  unfold fieldAddition at selected
  simp only [param, Bind.bind, Option.bind] at selected
  split at selected <;> try contradiction
  rename_i originalBody fields pos shape
  have steps := congrArg Prod.fst shape
  have ret := congrArg Prod.snd shape
  dsimp at steps ret
  cases chosen : fieldInitializer out.text fields (file.partTypes f.result.text) with
  | none => simp [chosen] at selected
  | some pair =>
    obtain ⟨kind, value⟩ := pair
    simp only [chosen, Bind.bind, Option.bind] at selected
    cases hm : matchingSum file kind root.text input.text a value with
    | none => simp [hm] at selected
    | some sym =>
      simp [hm] at selected
      obtain ⟨rfl, rfl⟩ := selected
      rw [steps, ret] at ev
      cases ev with
      | ret eval =>
        cases eval with
        | parts eval =>
          obtain ⟨r, output, evaluated⟩ := fieldInitializer_sound chosen eval
          have sum := matchingSum_sound hm evaluated source left right lo hi
          simp [Result.project, output, sum]

private def AdditionSearchSound (file : File) (check : AdditionSearch) : Prop :=
  ∀ {f c out input root a withMatch env original returned x y ty op},
    check f c out input a = some (ty, op) →
    c.parameter = some root →
    SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text returned →
    env.lookup root.text = some original →
    original.project [input] = some (.number x) →
    addendValue env a = some (.number y) →
    (if file.isLong ty then longMin else intMin) ≤ x + y →
    x + y ≤ (if file.isLong ty then longMax else intMax) →
    returned.project [out] = some (.number (x + y))

private theorem forwardedCalleeAddition_exact {file : File} {f : FnDecl} {p q : ParamDecl}
    {post : Predicate} {out input : Name} {ty : String} {op : OpSym} {withMatch : Bool}
    {original returned : Result} {x y : Int}
    {check : AdditionSearch} (sound : AdditionSearchSound file check)
    (selected : forwardedCalleeAddition file check f p q out input post = some (ty, op))
    (distinct : (q.name.text == p.name.text) = false)
    (body : SourceEvaluatesBody file withMatch [(p.name.text, original), (q.name.text, .number y)]
      f.steps f.returnValue f.result.text returned)
    (left : original.project [input] = some (.number x))
    (lo : (if file.isLong ty then longMin else intMin) ≤ x + y)
    (hi : x + y ≤ (if file.isLong ty then longMax else intMax)) :
    returned.project [out] = some (.number (x + y)) := by
  cases fields : post.fields with
  | none => simp [forwardedCalleeAddition, fields] at selected
  | some pair =>
    obtain ⟨calleeOut, calleeInput⟩ := pair
    cases param : post.parameter with
    | none => simp [forwardedCalleeAddition, fields, param] at selected
    | some root =>
      cases addend : post.addend with
      | none => simp [forwardedCalleeAddition, fields, param, addend] at selected
      | some value =>
        cases value with
        | literal => simp [forwardedCalleeAddition, fields, param, addend] at selected
        | parameter arg =>
          simp only [forwardedCalleeAddition, fields, param, addend] at selected
          split at selected <;> try contradiction
          rename_i mismatch
          have ⟨⟨⟨_, _⟩, rootName⟩, _⟩ :
              ((calleeOut.text = out.text ∧ calleeInput.text = input.text) ∧ root.text = p.name.text) ∧
                arg.text = q.name.text := by
            simpa only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] using mismatch
          cases callee : check f post out input (.parameter q.name) with
          | none => simp [callee, Bind.bind, Option.bind] at selected
          | some candidate =>
            obtain ⟨kind, symbol⟩ := candidate
            simp only [callee, Bind.bind, Option.bind] at selected
            split at selected <;> try contradiction
            cases selected
            exact sound callee param body (by simp [rootName]) left
              (by simp [addendValue, List.lookup_cons, distinct]) lo hi

private theorem forwardedFieldAddition_exact {file : File} {f : FnDecl} {c : Predicate}
    {out input root : Name} {a : FieldAddend} {withMatch : Bool}
    {env : Env} {original returned : Result} {x y : Int} {ty : String} {op : OpSym}
    {check : AdditionSearch} (sound : AdditionSearchSound file check)
    (selected : forwardedFieldAddition file check f c out input a = some (ty, op))
    (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text returned)
    (source : env.lookup root.text = some original)
    (left : original.project [input] = some (.number x))
    (right : addendValue env a = some (.number y))
    (lo : (if file.isLong ty then longMin else intMin) ≤ x + y)
    (hi : x + y ≤ (if file.isLong ty then longMax else intMax)) :
    returned.project [out] = some (.number (x + y)) := by
  simp only [forwardedFieldAddition, param] at selected
  split at selected <;> try contradiction
  rename_i receiver fn arg receiverType origin
  have eval := returnedInitializer_sound origin ev
  split at selected <;> try contradiction
  rename_i mismatch
  have ⟨receiverName, noTag⟩ :
      receiver.text = root.text ∧ choiceOf? file receiverType receiver.text = none := by
    simpa [Bool.or_eq_true] using mismatch
  cases eval with
  | method lookup nonempty receiverEv argsEv calleeEv =>
    simp only [lookup, Bind.bind, Option.bind] at selected
    split at selected <;> try contradiction
    rename_i p q params
    split at selected <;> try contradiction
    rename_i mismatchArg
    have ⟨distinct, argMatches⟩ :
        p.name.text ≠ q.name.text ∧ matchesAddend file q.type.text a arg = true := by
      simpa using mismatchArg
    have different : (q.name.text == p.name.text) = false := by simpa using Ne.symm distinct
    obtain ⟨post, _, guarantee⟩ := List.exists_of_findSome?_eq_some selected
    have actual := evaluatedBoundName noTag (by simpa [receiverName] using source) receiverEv
    cases actual
    rw [params] at argsEv calleeEv
    cases argsEv with
    | cons argEv restEv =>
      cases restEv with
      | nil =>
        have same := matchesAddend_sound argMatches argEv right
        cases same
        exact forwardedCalleeAddition_exact sound guarantee different
          (by simpa [bindParams] using calleeEv) left lo hi

private theorem checkedFieldAdditionAt_exact (file : File) (fuel : Nat) :
    AdditionSearchSound file (checkedFieldAdditionAt file fuel) := by
  induction fuel with
  | zero => exact fieldAddition_exact
  | succ fuel ih =>
    intro f c out input root a withMatch env original returned x y ty op selected param ev source left right lo hi
    cases direct : fieldAddition file f c out input a with
    | none =>
      exact forwardedFieldAddition_exact ih (by simpa [checkedFieldAdditionAt, direct] using selected)
        param ev source left right lo hi
    | some _ =>
      exact fieldAddition_exact (by simpa [checkedFieldAdditionAt, direct] using selected)
        param ev source left right lo hi

theorem checkedFieldAddition_exact {file : File} {f : FnDecl} {c : Predicate}
    {out input root : Name} {a : FieldAddend} {withMatch : Bool}
    {env : Env} {original returned : Result} {x y : Int} {ty : String} {op : OpSym}
    (selected : checkedFieldAddition file f c out input a = some (ty, op))
    (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text returned)
    (source : env.lookup root.text = some original)
    (left : original.project [input] = some (.number x))
    (right : addendValue env a = some (.number y))
    (lo : (if file.isLong ty then longMin else intMin) ≤ x + y)
    (hi : x + y ≤ (if file.isLong ty then longMax else intMax)) :
    returned.project [out] = some (.number (x + y)) :=
  checkedFieldAdditionAt_exact file file.fns.length selected param ev source left right lo hi

private theorem conditionalFieldAddition_exact {file : File} {f : FnDecl} {c : Predicate}
    {out input root : Name} {a : FieldAddend} {withMatch : Bool}
    {env : Env} {original returned : Result} {x y : Int} {ty : String} {op : OpSym}
    (selected : conditionalFieldAddition file f c out input a = some (ty, op))
    (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text returned)
    (source : env.lookup root.text = some original)
    (left : original.project [input] = some (.number x))
    (right : addendValue env a = some (.number y))
    (nonnegativeAddend : 0 ≤ (requiredAddendBounds (file.integerStorage ty) a f.pre).lo → 0 ≤ y)
    (lo : (if file.isLong ty then longMin else intMin) ≤ x + y)
    (hi : x + y ≤ (if file.isLong ty then longMax else intMax)) :
    returned.project [out] = some (.number (x + y)) := by
  simp only [conditionalFieldAddition, param] at selected
  split at selected <;> try contradiction
  rename_i cmp lhs zero pos operandType yes no conditionalPos origin
  have evaluated := returnedInitializer_sound origin ev
  split at selected <;> try contradiction
  rename_i follows
  simp only [Bool.and_eq_true, beq_iff_eq] at follows
  obtain ⟨⟨⟨comparison, zeroText⟩, operand⟩, identity⟩ := follows
  cases alternative : checkedFieldAddition file
      { f with steps := no.steps.getD [], returnValue := no.result } c out input a with
  | none => simp [alternative, Bind.bind, Option.bind] at selected
  | some pair =>
    obtain ⟨kind, sym⟩ := pair
    simp only [alternative, Bind.bind, Option.bind] at selected
    split at selected <;> try contradiction
    rename_i nonnegative
    cases selected
    cases evaluated with
    | ifValue mode leftEval rightEval branch =>
      dsimp only at branch
      split at branch
      · rename_i test
        have leftEq := matchesAddend_sound operand leftEval right
        cases leftEq
        cases rightEval
        have nonpositive : y ≤ 0 := by simpa [comparison, zeroText, Op.test] using test
        have yZero : y = 0 := Int.le_antisymm nonpositive (nonnegativeAddend nonnegative)
        obtain ⟨v, output, inputValue⟩ := returnsInput_sound identity branch source ⟨_, left⟩
        rw [left] at inputValue
        cases inputValue
        simpa [yZero] using output
      · exact checkedFieldAddition_exact alternative param branch source left right lo hi

/-- An evaluated result has the declared sum, including a proved zero-addend path. -/
theorem postFieldAddition_exact {file : File} {f : FnDecl} {c : Predicate}
    {out input root : Name} {a : FieldAddend} {withMatch : Bool}
    {env : Env} {original returned : Result} {x y : Int} {ty : String} {op : OpSym}
    (selected : postFieldAddition file f c out input a = some (ty, op))
    (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text returned)
    (source : env.lookup root.text = some original)
    (left : original.project [input] = some (.number x))
    (right : addendValue env a = some (.number y))
    (nonnegativeAddend : checkedFieldAddition file f c out input a = none →
      0 ≤ (requiredAddendBounds (file.integerStorage ty) a f.pre).lo → 0 ≤ y)
    (lo : (if file.isLong ty then longMin else intMin) ≤ x + y)
    (hi : x + y ≤ (if file.isLong ty then longMax else intMax)) :
    returned.project [out] = some (.number (x + y)) := by
  cases direct : checkedFieldAddition file f c out input a with
  | none =>
    exact conditionalFieldAddition_exact (by simpa [postFieldAddition, direct] using selected)
      param ev source left right (nonnegativeAddend direct) lo hi
  | some _ =>
    exact checkedFieldAddition_exact (by simpa [postFieldAddition, direct] using selected)
      param ev source left right lo hi

/-- For an admitted input, a proved field sum equals mathematical addition. -/
theorem fieldAdditionCheck_sound {file : File} {f : FnDecl} {c : Predicate}
    {out input root : Name} {a : FieldAddend} {withMatch : Bool}
    {env : Env} {original returned : Result} {x y : Int}
    (passed : (fieldAdditionCheck file f c out input a).error? = none)
    (param : c.parameter = some root)
    (ev : SourceEvaluatesBody file withMatch env f.steps f.returnValue f.result.text returned)
    (source : env.lookup root.text = some original)
    (left : original.project [input] = some (.number x))
    (right : addendValue env a = some (.number y))
    (admitted : ∀ pre ∈ f.pre, matchesSumRequirement root input a pre = true → Holds pre (x + y))
    (addendAdmitted : ∀ pre ∈ f.pre, matchesAddendRequirement a pre = true → Holds pre y)
    (bounds : ∀ ty op, postFieldAddition file f c out input a = some (ty, op) →
      (integerBounds (file.integerStorage ty)).contains (.number x) ∧
      (addendBounds (file.integerStorage ty) a).contains (.number y)) :
    returned.project [out] = some (.number (x + y)) := by
  unfold fieldAdditionCheck Check.error? at passed
  dsimp only at passed
  split at passed <;> try contradiction
  rename_i ty op selected
  split at passed <;> try contradiction
  rename_i safe
  obtain ⟨⟨leftValue, leftEq, lx, hx⟩, baseRight⟩ := bounds ty op selected
  obtain ⟨rightValue, rightEq, ly, hy⟩ := requiredAddendBounds_sound baseRight addendAdmitted
  cases Result.number.inj leftEq
  cases Result.number.inj rightEq
  simp only [guaranteedSumBounds, param, Option.any, sumFits, decide_eq_true_eq] at safe
  have within := sumBounds_contain
    ⟨(integerBounds (file.integerStorage ty)).lo + (requiredAddendBounds (file.integerStorage ty) a f.pre).lo,
      (integerBounds (file.integerStorage ty)).hi + (requiredAddendBounds (file.integerStorage ty) a f.pre).hi⟩
    (f.pre.filter (matchesSumRequirement root input a)) (x + y) (Int.add_le_add lx ly) (Int.add_le_add hx hy)
    (fun pre h => admitted pre (List.mem_filter.mp h).1 (List.mem_filter.mp h).2)
  change _ ≤ (sumBounds file ty (requiredAddendBounds (file.integerStorage ty) a f.pre) _).lo ∧ (sumBounds file ty (requiredAddendBounds (file.integerStorage ty) a f.pre) _).hi ≤ _ at safe
  have lo := Int.le_trans safe.1 within.1
  have hi := Int.le_trans within.2 safe.2
  exact postFieldAddition_exact selected param ev source left right (fun _ lower => Int.le_trans lower ly) lo hi

end Buttermilk.Verification
