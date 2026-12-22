import Buttermilk.Precondition

namespace Buttermilk.Verification.Relations

abbrev compare := RelationalGuards.compare

/-- Resolve a requirement in the input environment, including a record field. -/
def holds (env : Env) (c : Predicate) : Bool := (do
  let rhs ← c.parameter
  let .number x ← env.lookup c.subject.text | none
  let r ← env.lookup rhs.text
  let .number y ← r.project c.field.toList | none
  return compare c.comparison x y : Option Bool).getD false

/-- A checked result comparison with no offset gives exactly the relation
on the newly bound value and the argument path that supplied the input. -/
theorem binding_holds {env : Env} {post : Predicate} {name root : Name}
    {field : Option Name} {value : Result} {x y : Int}
    (distinct : root.text ≠ name.text)
    (source : env.lookup root.text = some value)
    (argument : value.project field.toList = some (.number y))
    (plain : threshold (relativeTarget post) = 0)
    (guarantee : Holds (relativeTarget post) (x - y)) :
    holds ((name.text, .number x) :: env)
      { post with subject := name, parameter := some root, field := field } = true := by
  simp [holds, List.lookup_cons, beq_eq_false_iff_ne.mpr distinct, source, argument]
  cases h : post.comparison <;>
    simp only [Holds, plain] at guarantee <;> simp [compare, RelationalGuards.compare, relativeTarget, h] at * <;> omega

private def valid (file : File) (f : FnDecl) (c : Predicate) : Bool := (do
  let rhs ← c.parameter
  let l ← f.params.find? (·.name.text == c.subject.text)
  let r ← f.params.find? (·.name.text == rhs.text)
  let ty ← followParts file r.type.text c.field.toList
  return !f.entry && c.subject.text != rhs.text && l.type.text == ty && intBacked file ty
    : Option Bool).getD false

private def entails (op : Comparison) (a b : Bounds) : Bool :=
  match op with
  | .lt => decide (a.hi < b.lo) | .le => decide (a.hi ≤ b.lo)
  | .gt => decide (a.lo > b.hi) | .ge => decide (a.lo ≥ b.hi)
  | .eq => decide (a.lo = b.hi ∧ a.hi = b.lo)
  | .ne => decide (a.hi < b.lo ∨ b.hi < a.lo)

private theorem entails_sound {op : Comparison} {a b : Bounds} {x y : Int}
    (ok : entails op a b = true) (ha : a.lo ≤ x ∧ x ≤ a.hi)
    (hb : b.lo ≤ y ∧ y ≤ b.hi) : compare op x y = true := by
  cases op <;> simp [entails, compare, RelationalGuards.compare] at * <;> omega

structure CallSite where
  fn : String
  rule : Predicate
  lhs : Value
  rhs : Value
  lty : String
  rty : String
  scope : Scope
  records : RecordScope
  assumptions : List Predicate

private def matchesRule (name other : Name) (target source : Predicate) : Bool :=
  source.subject.text == name.text && source.parameter.map (·.text) == some other.text &&
  source.field.map (·.text) == target.field.map (·.text) &&
  decide (source.comparison = target.comparison)

private def forwarded (file : File) (o : CallSite) : Bool :=
  match o.lhs, o.rhs with
  | .path x [], .path y [] =>
    (choiceOf? file o.lty x.text).isNone && (choiceOf? file o.rty y.text).isNone &&
      o.assumptions.any (matchesRule x y o.rule)
  | _, _ => false

private def right (file : File) (o : CallSite) : Estimate :=
  match o.rule.field with
  | none => estimateCall file o.scope o.rty o.rhs
  | some field => receiverFieldEstimate file o.scope o.records o.rty field o.rhs

private def guarded (file : File) (o : CallSite) : Bool :=
  match o.lhs, o.rhs with
  | .path x xs, .path y ys =>
    (choiceOf? file o.lty x.text).isNone && (choiceOf? file o.rty y.text).isNone &&
      RelationalGuards.proves o.records.relations ⟨x.text, xs.map Name.text⟩
        ⟨y.text, (ys ++ o.rule.field.toList).map Name.text⟩ o.rule.comparison
  | _, _ => false

private theorem guarded_sound {file : File} {o : CallSite} {env : Env} {withMatch : Bool}
    {l r : Result} (ok : guarded file o = true)
    (models : RelationalGuards.Models o.records.relations env)
    (left : SourceEvaluates file withMatch env o.lhs o.lty l)
    (right : SourceEvaluates file withMatch env o.rhs o.rty r) :
    ∃ x y, l = .number x ∧ r.project o.rule.field.toList = some (.number y) ∧
      compare o.rule.comparison x y = true := by
  unfold guarded at ok
  split at ok <;> try contradiction
  rename_i x xs y ys leftPath rightPath
  rw [leftPath] at left
  rw [rightPath] at right
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨noLeft, noRight⟩, proof⟩ := ok
  obtain ⟨a, b, first, second, order⟩ := RelationalGuards.proves_sound models proof
  have input := RelationalGuards.read_evaluated_path (suffix := []) noLeft (by simpa using first) left
  have balance := RelationalGuards.read_evaluated_path noRight second right
  exact ⟨a, b, by simpa [Result.project] using input, balance, order⟩

def passes (file : File) (o : CallSite) : Bool :=
  (forwarded file o || guarded file o) ||
  match estimateCall file o.scope o.lty o.lhs, right file o with
  | .known a, .known b => entails o.rule.comparison a b
  | _, _ => false

/-- A passing pair of arguments satisfies its comparison in any modeled scope. -/
theorem passes_sound {file : File} {o : CallSite} {env : Env} {withMatch : Bool}
    {l r : Result} (ok : passes file o = true) (hs : Models o.scope env)
    (hr : RecordModels o.records env)
    (hg : RelationalGuards.Models o.records.relations env)
    (ha : ∀ c ∈ o.assumptions, c.parameter.isSome → holds env c = true)
    (hl : SourceEvaluates file withMatch env o.lhs o.lty l)
    (he : SourceEvaluates file withMatch env o.rhs o.rty r) :
    ∃ x y, l = .number x ∧ r.project o.rule.field.toList = some (.number y) ∧
      compare o.rule.comparison x y = true := by
  simp only [passes, Bool.or_eq_true] at ok
  rcases ok with (forward | guardProof) | interval
  · unfold forwarded at forward
    split at forward <;> try contradiction
    rename_i x y leftEq rightEq
    rw [leftEq] at hl
    rw [rightEq] at he
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true] at forward
    obtain ⟨⟨noX, noY⟩, c, mem, matched⟩ := forward
    simp only [matchesRule, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at matched
    obtain ⟨⟨⟨name, other⟩, field⟩, op⟩ := matched
    cases p : c.parameter with
    | none => simp [p] at other
    | some param =>
      simp [p] at other
      have h := ha c mem (by simp [p])
      simp only [holds, p, name, other, op, Option.bind_eq_bind, Option.bind] at h
      cases a : env.lookup x.text with
      | none => simp [a] at h
      | some lhs =>
        have eq := evaluatedBoundName noX a hl
        cases lhs <;> simp [a] at h
        cases b : env.lookup y.text with
        | none => simp [b] at h
        | some rhs =>
          have eqr := evaluatedBoundName noY b he
          subst r
          have project : rhs.project c.field.toList = rhs.project o.rule.field.toList := by
            cases cf : c.field <;> cases ofld : o.rule.field <;> simp [cf, ofld] at field ⊢
            exact Result.project_text field
          rw [b] at h
          simp only [project] at h
          cases proj : rhs.project o.rule.field.toList with
          | none => simp [proj] at h
          | some value =>
            cases value <;> simp [proj] at h
            exact ⟨_, _, eq, rfl, h⟩
  · exact guarded_sound guardProof hg hl he
  · split at interval <;> try contradiction
    rename_i a b leftBound rightBound
    obtain ⟨x, xl, lo, hi⟩ := estimateCall_sound hs _ leftBound hl
    have rightValue : ∃ y, r.project o.rule.field.toList = some (.number y) ∧ b.lo ≤ y ∧ y ≤ b.hi := by
      unfold right at rightBound
      split at rightBound
      · obtain ⟨y, yr, bounds⟩ := estimateCall_sound hs _ rightBound he
        exact ⟨y, by simp [*, Result.project], bounds⟩
      · simpa [*] using receiverFieldEstimate_sound rightBound hs hr he
    obtain ⟨y, yr, bounds⟩ := rightValue
    exact ⟨x, y, xl, yr, entails_sound interval ⟨lo, hi⟩ bounds⟩

private def sitesAt (file : File) (scope : Scope) (records : RecordScope)
    (assumptions : List Predicate) (key : String) (args : List Value) : List CallSite :=
  match file.fnNamed? key with
  | none => []
  | some f =>
    let pairs := f.params.zip args
    f.relations.filterMap fun rule => do
      guard (valid file f rule)
      let rhs ← rule.parameter
      let (l, a) ← pairs.find? (·.1.name.text == rule.subject.text)
      let (r, b) ← pairs.find? (·.1.name.text == rhs.text)
      return ⟨key, rule, a, b, l.type.text, r.type.text, scope, records, assumptions⟩

def sites (file : File) : List CallSite :=
  if file.fns.all (·.relations.isEmpty) then [] else
  walkFileValues file fun scope records assumptions v =>
    match v with
    | .call fn args => sitesAt file scope records assumptions fn.text args
    | .method receiver fn args ty =>
      sitesAt file scope records assumptions (methodKey ty fn.text) (receiver :: args)
    | _ => []

private def failure (file : File) (o : CallSite) : Option Error :=
  if passes file o then none else
    let field := (o.rule.field.map (fun n => "." ++ n.text)).getD ""
    let rule := describe { o.rule with field := none } ++ field
    some { id := .K4, position := o.lhs.position, found := .text (firstToken o.lhs)
           message := s!"cannot establish `{rule}` for `{o.fn}`"
           fix := "pass arguments whose bounds or branch guards establish the comparison" }

def errors (file : File) : List Error :=
  if file.fns.all (·.relations.isEmpty) then [] else
    (file.fns.flatMap fun f => f.relations.filterMap fun c =>
      if valid file f c then none else some {
        id := ErrorId.K2, position := c.position, found := Found.text (c.parameter.map (·.text) |>.getD "")
        message := s!"invalid relational requirement of `{f.name.text}`"
        fix := "compare distinct parameters of the same integer-backed type in a pure function" }) ++
    (sites file).filterMap (failure file)

theorem accepted {file : File} (clean : errors file = []) {o : CallSite}
    (present : o ∈ sites file) : passes file o = true := by
  unfold errors at clean
  split at clean
  · rename_i none
    simp [sites, none] at present
  · have noFailures := (List.append_eq_nil_iff.mp clean).2
    cases eq : passes file o with
    | true => rfl
    | false =>
      have bad : (failure file o).isSome := by simp [failure, eq]
      cases h : failure file o with
      | none => simp [h] at bad
      | some err =>
        have mem : err ∈ (sites file).filterMap (failure file) :=
          List.mem_filterMap.mpr ⟨o, present, h⟩
        rw [noFailures] at mem
        contradiction

end Buttermilk.Verification.Relations
