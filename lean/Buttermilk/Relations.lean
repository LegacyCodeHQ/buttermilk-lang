import Buttermilk.Postcondition
import Buttermilk.RelationalOffsets
import Buttermilk.RelationalGaps

namespace Buttermilk.Verification.Relations

abbrev compare := RelationalGuards.compare

/-- Resolve a requirement in the input environment, including a record field. -/
def holds (env : Env) (c : Predicate) : Bool := (do
  let rhs ← c.parameter
  let l ← env.lookup c.subject.text
  let .number x ← l.project c.subjectPath | none
  let r ← env.lookup rhs.text
  let .number y ← r.project (c.field.toList ++ c.fieldTail) | none
  return compare c.comparison x (y + c.relationShift) : Option Bool).getD false

/-- Bind a checked numeric comparison to the result and to the argument's
original field path. -/
theorem boundComparison_holds {env : Env} {post : Predicate} {name root : Name}
    {path : List Name} {result value : Result} {x y : Int}
    (distinct : root.text ≠ name.text)
    (selected : result.project post.subjectPath = some (.number x))
    (source : env.lookup root.text = some value)
    (argument : value.project path = some (.number y))
    (guarantee : compare post.comparison x (y + post.relationShift) = true) :
    holds ((name.text, result) :: env)
      { post with subject := name, parameter := some root, field := path.head?, fieldTail := path.drop 1 } = true := by
  cases path <;>
    simp [holds, List.lookup_cons, beq_eq_false_iff_ne.mpr distinct, selected, source, argument, guarantee]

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
      { post with subject := name, subjectPath := [], parameter := some root, field := field, fieldTail := [], relationShift := 0 } = true := by
  simp [holds, Result.project, List.lookup_cons, beq_eq_false_iff_ne.mpr distinct, source, argument]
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
  directFacts : List Predicate := []

private def matchesRule (name other : Name) (target source : Predicate) : Bool :=
  source.subject.text == name.text && source.subjectPath.isEmpty && source.parameter.map (·.text) == some other.text &&
  source.field.map (·.text) == target.field.map (·.text) && source.fieldTail.isEmpty && source.relationShift == 0 &&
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

private def predicateEdges (state : RelationalGuards.State) (c : Predicate) : List RelationalGuards.Edge :=
  match c.parameter, RelationalOffsets.comparisonFromBounds c.comparison ⟨c.relationShift, c.relationShift⟩ with
  | some rhs, some order =>
    RelationalGuards.comparisonEdges order
      (RelationalGuards.canonical state ⟨c.subject.text, c.subjectPath.map Name.text⟩)
      (RelationalGuards.canonical state ⟨rhs.text, (c.field.toList ++ c.fieldTail).map Name.text⟩)
  | _, _ => []

def withAssumptions (state : RelationalGuards.State) (assumptions : List Predicate) :
    RelationalGuards.State :=
  { state with edges := state.edges ++ assumptions.flatMap (predicateEdges state) }

private theorem holds_paths {env : Env} {c : Predicate} {rhs : Name}
    (named : c.parameter = some rhs) (established : holds env c = true) :
    ∃ x y, (RelationalGuards.Path.mk c.subject.text (c.subjectPath.map Name.text)).read env = some (.number x) ∧
      (RelationalGuards.Path.mk rhs.text ((c.field.toList ++ c.fieldTail).map Name.text)).read env = some (.number y) ∧
      compare c.comparison x (y + c.relationShift) = true := by
  cases left : env.lookup c.subject.text with
  | none => simp [holds, named, left] at established
  | some value =>
    cases part : value.project c.subjectPath with
    | none => simp [holds, named, left, part] at established
    | some number =>
    cases number <;> simp [holds, named, left, part] at established
    case number x =>
      cases right : env.lookup rhs.text with
      | none => simp [right] at established
      | some record =>
        cases read : record.project (c.field.toList ++ c.fieldTail) with
        | none => simp [right, read] at established
        | some field =>
          cases field <;> simp [right, read] at established
          case number y =>
            refine ⟨x, y, Option.bind_eq_some_iff.mpr ⟨value, left,
                (projectNames (b := c.subjectPath) (by simp [RelationalGuards.Path.names, Function.comp_def])).trans part⟩,
              Option.bind_eq_some_iff.mpr ⟨record, right, ?_⟩, established⟩
            exact (projectNames (b := c.field.toList ++ c.fieldTail) (by simp [RelationalGuards.Path.names, Function.comp_def])).trans read

theorem withAssumptions_sound {state : RelationalGuards.State} {env : Env} {assumptions : List Predicate}
    (models : RelationalGuards.Models state env)
    (admitted : ∀ c ∈ assumptions, c.parameter.isSome → holds env c = true) :
    RelationalGuards.Models (withAssumptions state assumptions) env := by
  refine ⟨?_, models.2⟩
  intro edge present
  simp only [withAssumptions, List.mem_append, List.mem_flatMap] at present
  rcases present with existing | ⟨c, included, derived⟩
  · exact models.1 edge existing
  · cases named : c.parameter with
    | none => simp [predicateEdges, named] at derived
    | some rhs =>
      obtain ⟨x, y, left, right, comparison⟩ := holds_paths named (admitted c included (by simp [named]))
      cases order : RelationalOffsets.comparisonFromBounds c.comparison ⟨c.relationShift, c.relationShift⟩ with
      | none => simp [predicateEdges, named, order] at derived
      | some ord =>
        exact RelationalGuards.comparisonEdges_sound
          ((RelationalGuards.canonical_read models.2 _).trans left)
          ((RelationalGuards.canonical_read models.2 _).trans right)
          (RelationalOffsets.comparisonFromBounds_sound order (Int.le_refl _) (Int.le_refl _) comparison)
          (by simpa [predicateEdges, named, order] using derived)

private def gapEdges (state : RelationalGuards.State) (c : Predicate) : List RelationalGaps.Edge :=
  match c.parameter with
  | none => []
  | some rhs =>
    let left := RelationalGuards.canonical state ⟨c.subject.text, c.subjectPath.map Name.text⟩
    let right := RelationalGuards.canonical state ⟨rhs.text, (c.field.toList ++ c.fieldTail).map Name.text⟩
    match c.comparison with
    | .lt => [⟨left, right, 1 - c.relationShift⟩]
    | .le => [⟨left, right, -c.relationShift⟩]
    | .gt => [⟨right, left, 1 + c.relationShift⟩]
    | .ge => [⟨right, left, c.relationShift⟩]
    | .eq => [⟨left, right, -c.relationShift⟩, ⟨right, left, c.relationShift⟩]
    | .ne => []

def gaps (state : RelationalGuards.State) (assumptions : List Predicate) : List RelationalGaps.Edge :=
  state.edges.map RelationalGaps.fromOrder ++ assumptions.flatMap (gapEdges state)

theorem gaps_sound {state : RelationalGuards.State} {env : Env} {assumptions : List Predicate}
    (models : RelationalGuards.Models state env)
    (admitted : ∀ c ∈ assumptions, c.parameter.isSome → holds env c = true) :
    ∀ edge ∈ gaps state assumptions, edge.Holds env := by
  intro edge member
  simp only [gaps, List.mem_append, List.mem_map, List.mem_flatMap] at member
  rcases member with ⟨original, included, rfl⟩ | ⟨c, included, derived⟩
  · exact RelationalGaps.fromOrder_sound (models.1 original included)
  · cases named : c.parameter with
    | none => simp [gapEdges, named] at derived
    | some rhs =>
      obtain ⟨x, y, left, right, compared⟩ := holds_paths named (admitted c included (by simp [named]))
      have first := (RelationalGuards.canonical_read models.2 _).trans left
      have second := (RelationalGuards.canonical_read models.2 _).trans right
      simp only [List.map_append] at second
      cases cmp : c.comparison <;> simp [gapEdges, named, cmp, compare, RelationalGuards.compare] at derived compared
      case gt => subst edge; exact ⟨y, x, second, first, by simp; omega⟩
      case ge => subst edge; exact ⟨y, x, second, first, by simp; omega⟩
      case lt => subst edge; exact ⟨x, y, first, second, by simp; omega⟩
      case le => subst edge; exact ⟨x, y, first, second, by simp; omega⟩
      case eq =>
        rcases derived with forward | backward
        · subst edge
          exact ⟨x, y, first, second, by simp; omega⟩
        · subst edge
          exact ⟨y, x, second, first, by simp; omega⟩

theorem forgetAssumptions_sound {assumptions : List Predicate} {env : Env}
    {name : String} {r : Result} (models : (∀ c ∈ assumptions, c.parameter.isSome → holds env c = true)) :
    ∀ c ∈ forgetSumName name assumptions, c.parameter.isSome → holds ((name, r) :: env) c = true := by
  intro c member named
  obtain ⟨existing, kept⟩ := List.mem_filter.mp member
  cases parameter : c.parameter with
  | none => simp [parameter] at named
  | some rhs =>
    simp only [Bool.and_eq_true, parameter, Option.all_some] at kept
    have unaffected : (c.subject.text == name) = false ∧ (rhs.text == name) = false := by
      simpa [bne] using kept.1
    simpa [holds, parameter, List.lookup_cons, unaffected.1, unaffected.2] using
      (show holds env c = true from models c existing named)

private def guarded (file : File) (o : CallSite) : Bool :=
  match o.lhs, o.rhs with
  | .path x xs, .path y ys =>
    (choiceOf? file o.lty x.text).isNone && (choiceOf? file o.rty y.text).isNone &&
      RelationalGuards.proves (withAssumptions o.records.relations o.assumptions) ⟨x.text, xs.map Name.text⟩
        ⟨y.text, (ys ++ o.rule.field.toList).map Name.text⟩ o.rule.comparison
  | _, _ => false

private theorem guarded_sound {file : File} {o : CallSite} {env : Env} {withMatch : Bool}
    {l r : Result} (ok : guarded file o = true)
    (models : RelationalGuards.Models o.records.relations env)
    (admitted : ∀ c ∈ o.assumptions, c.parameter.isSome → holds env c = true)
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
  obtain ⟨a, b, first, second, order⟩ := RelationalGuards.proves_sound (withAssumptions_sound models admitted) proof
  have input := RelationalGuards.read_evaluated_path (suffix := []) noLeft (by simpa using first) left
  have balance := RelationalGuards.read_evaluated_path noRight second right
  exact ⟨a, b, by simpa [Result.project] using input, balance, order⟩

private def CallSite.directName (o : CallSite) : Name :=
  ⟨"#call-result", o.lhs.position⟩

private def CallSite.directGraph (o : CallSite) : RelationalGuards.State :=
  let name := o.directName.text
  withAssumptions (RelationalGuards.forget o.records.relations name)
    (o.directFacts ++ forgetSumName name o.assumptions)

private def directPasses (file : File) (o : CallSite) : Bool :=
  match o.rhs with
  | .path y ys =>
    !o.directFacts.isEmpty && y.text != o.directName.text &&
      (choiceOf? file o.rty y.text).isNone &&
      RelationalGuards.proves o.directGraph ⟨o.directName.text, []⟩
        ⟨y.text, (ys ++ o.rule.field.toList).map Name.text⟩ o.rule.comparison
  | _ => false

/-- Each direct fact models the result of the argument expression. -/
def CallSite.DirectModels (o : CallSite) (env : Env) (value : Result) : Prop :=
  ∀ fact ∈ o.directFacts, fact.parameter.isSome → holds ((o.directName.text, value) :: env) fact = true

private theorem directPasses_sound {file : File} {o : CallSite} {env : Env} {withMatch : Bool}
    {l r : Result} (ok : directPasses file o = true)
    (models : RelationalGuards.Models o.records.relations env)
    (admitted : ∀ c ∈ o.assumptions, c.parameter.isSome → holds env c = true)
    (direct : o.DirectModels env l)
    (right : SourceEvaluates file withMatch env o.rhs o.rty r) :
    ∃ x y, l = .number x ∧ r.project o.rule.field.toList = some (.number y) ∧
      compare o.rule.comparison x y = true := by
  unfold directPasses at ok
  split at ok <;> try contradiction
  rename_i root parts shape
  rw [shape] at right
  simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨_, distinct⟩, notTag⟩, proof⟩ := ok
  have graph : RelationalGuards.Models o.directGraph ((o.directName.text, l) :: env) := by
    refine withAssumptions_sound (RelationalGuards.forget_sound models) ?_
    intro c member named
    rcases List.mem_append.mp member with new | prior
    · exact direct c new named
    · exact forgetAssumptions_sound admitted c prior named
  obtain ⟨x, y, readLeft, readRight, compared⟩ := RelationalGuards.proves_sound graph proof
  have same : l = .number x := by
    simpa [RelationalGuards.Path.read, RelationalGuards.Path.names, Result.project, List.lookup_cons] using readLeft
  have source : (RelationalGuards.Path.mk root.text (List.map Name.text (parts ++ o.rule.field.toList))).read env =
      some (.number y) := by
    simpa [RelationalGuards.Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr distinct] using readRight
  exact ⟨x, y, same, RelationalGuards.read_evaluated_path notTag source right, compared⟩

def passes (file : File) (o : CallSite) : Bool :=
  ((forwarded file o || guarded file o) || directPasses file o) ||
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
    (he : SourceEvaluates file withMatch env o.rhs o.rty r) (hd : o.DirectModels env l) :
    ∃ x y, l = .number x ∧ r.project o.rule.field.toList = some (.number y) ∧
      compare o.rule.comparison x y = true := by
  simp only [passes, Bool.or_eq_true] at ok
  rcases ok with ((forward | guardProof) | direct) | interval
  · unfold forwarded at forward
    split at forward <;> try contradiction
    rename_i x y leftEq rightEq
    rw [leftEq] at hl
    rw [rightEq] at he
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true] at forward
    obtain ⟨⟨noX, noY⟩, c, mem, matched⟩ := forward
    simp only [matchesRule, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at matched
    obtain ⟨⟨⟨⟨⟨⟨name, whole⟩, other⟩, field⟩, tail⟩, shift⟩, op⟩ := matched
    cases p : c.parameter with
    | none => simp [p] at other
    | some param =>
      simp [p] at other
      have h := ha c mem (by simp [p])
      simp only [holds, p, name, whole, Result.project, other, op, tail, shift, Int.add_zero, List.append_nil, Option.bind_eq_bind, Option.bind] at h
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
  · exact guarded_sound guardProof hg ha hl he
  · exact directPasses_sound direct hg ha hd he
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
      return ⟨key, rule, a, b, l.type.text, r.type.text, scope, records, assumptions, []⟩

def callParts : Value → Option (String × List Value)
  | .call fn args => some (fn.text, args)
  | .method receiver fn args ty => some (methodKey ty fn.text, receiver :: args)
  | _ => none

abbrev ClaimCheck := FnDecl → Claim → Bool

private def writtenComparison (claim : Claim) : Option (Name × List Name × Comparison × Value) :=
  match claim.each, claim.given, claim.holds with
  | none, none, .compare (.path subject selected) comparison rhs => some (subject, selected, comparison, rhs)
  | _, _, _ => none

/-- Take a consequence that callers can put on the ordinary ordering graph. -/
def selectedClaim (file : File) (checked : ClaimCheck) (f : FnDecl) (claim : Claim) : Option Predicate := do
  let (subject, subjectPath, comparison, rhs) ← writtenComparison claim
  guard (subject.text == "result" && (followParts file f.result.text subjectPath).any (intBacked file) && checked f claim)
  let (input, parts, shift) ← RelationalOffsets.splitRight rhs
  let bounds ← shift.bounds (contractScope file f)
  let (order, retainedShift) ← RelationalOffsets.exportOrder comparison bounds
  return {
    subject, subjectPath, comparison := order, parameter := some input, literal := "0", position := claim.keyword
    field := parts.head?, fieldTail := parts.drop 1, relationShift := retainedShift }

theorem selectedClaim_details {file : File} {checked : ClaimCheck} {f : FnDecl} {c : Claim} {fact : Predicate}
    (selected : selectedClaim file checked f c = some fact) :
    ∃ (input : Name) (parts : List Name) (shift : RelationalOffsets.Offset) (bounds : Bounds) (comparison : Comparison),
      c.given = none ∧ c.holds = .compare (.path fact.subject fact.subjectPath) comparison (shift.apply (.path input parts)) ∧
      fact.subject.text = "result" ∧ checked f c = true ∧ fact.parameter = some input ∧
      fact.field.toList ++ fact.fieldTail = parts ∧
      shift.bounds (contractScope file f) = some bounds ∧
      RelationalOffsets.exportOrder comparison bounds = some (fact.comparison, fact.relationShift) ∧
      (∀ (sub : Bool) (op : OpSym) (value : Value), shift = .term sub op value →
        (op.op = .minus ∧ sub = true) ∨ (op.op = .plus ∧ sub = false)) := by
  unfold selectedClaim at selected
  simp only [Option.bind_eq_bind, Option.pure_def] at selected
  obtain ⟨⟨subject, path, cmp, rhs⟩, written, selected⟩ := Option.bind_eq_some_iff.mp selected
  simp only [guard] at selected
  split at selected <;> try contradiction
  rename_i allowed
  simp only [Option.bind_some, Option.pure_def] at selected
  obtain ⟨⟨input, parts, shift⟩, parsed, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨bounds, known, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨⟨order, retainedShift⟩, consequence, selected⟩ := Option.bind_eq_some_iff.mp selected
  cases selected
  obtain ⟨shape, operator⟩ := RelationalOffsets.splitRight_details parsed
  have syntaxDetails : c.given = none ∧ c.holds = .compare (.path subject path) cmp rhs := by
    unfold writtenComparison at written
    split at written <;> try contradiction
    rename_i _ given comparison
    cases written
    exact ⟨given, comparison⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at allowed
  exact ⟨input, parts, shift, bounds, cmp, syntaxDetails.1, syntaxDetails.2.trans (congrArg _ shape),
    allowed.1.1, allowed.2, rfl, by cases parts <;> simp, known, consequence, operator⟩

/-- A checked clause in difference form has the same shift when transferred. -/
def postFact (post : Predicate) : Predicate :=
  { post with offsets := [], subjectPath := [], relationShift := threshold (relativeTarget post) }

theorem postFact_holds {post : Predicate} {env : Env} {input : Name} {root : Result} {x y : Int}
    (named : post.parameter = some input)
    (left : env.lookup post.subject.text = some (.number x))
    (right : env.lookup input.text = some root)
    (projected : root.project (post.field.toList ++ post.fieldTail) = some (.number y))
    (checked : Holds (relativeTarget post) (x - y)) :
    holds env (postFact post) = true := by
  cases cmp : post.comparison <;>
    simp [Holds, relativeTarget, cmp] at checked <;>
    simp [holds, postFact, Result.project, named, left, right, projected, cmp, compare, RelationalGuards.compare, relativeTarget] <;>
    omega

/-- Numeric comparisons accepted by the two guarantee checkers. -/
def checkedComparisons (file : File) (claims : ClaimCheck) (g : FnDecl) : List Predicate :=
  (g.post.filterMap fun c =>
    if c.parameter.isSome && (checkGuarantee file g c).error?.isNone then
      some (postFact c)
    else none) ++
  g.claims.filterMap (selectedClaim file claims g)

private def transfer (file : File) (g : FnDecl) (args : List Value) (guards : GuardScope)
    (localName : Name) (post : Predicate) : Option Predicate := do
  guard (post.offsets.isEmpty && post.fields.isNone &&
    post.sumField.isNone && post.addend.isNone && post.subject.text == "result")
  let input ← post.parameter
  let (p, .path root path) ← (g.params.zip args).find? (·.1.name.text == input.text) | none
  let fields := post.field.toList ++ post.fieldTail
  let ty ← followParts file p.type.text fields
  guard (followParts file g.result.text post.subjectPath == some ty && intBacked file ty && (guards.lookup root.text).isSome &&
    root.text != localName.text && input.text != "result" && (choiceOf? file p.type.text root.text).isNone)
  let projection := path ++ fields
  return { post with
    subject := localName, parameter := some root
    field := projection.head?, fieldTail := projection.drop 1 }

private def CallSite.withFacts (o : CallSite) (facts : BindingFacts) : CallSite :=
  { o with directFacts := facts o.scope o.records o.assumptions o.directName o.lhs }

/-- Every call requirement passes before its result comparison is reused. -/
def ready (file : File) (children : BindingFacts) (scope : Scope) (records : RecordScope)
    (assumptions : List Predicate) (key : String) (args : List Value) (g : FnDecl) : Bool :=
  !g.entry && (g.post.any (·.parameter.isSome) || !g.claims.isEmpty) && g.relations.all (valid file g) &&
    (obligation file scope records assumptions key args).all (fun o => (argumentCheck file o).error?.isNone) &&
    (sitesAt file scope records assumptions key args).all (fun o => passes file (o.withFacts children))

private def composeOrder : Comparison → Comparison → Option Comparison
  | .eq, inner | inner, .eq => some inner
  | .le, .le => some .le
  | .ge, .ge => some .ge
  | .lt, .lt | .lt, .le | .le, .lt => some .lt
  | .gt, .gt | .gt, .ge | .ge, .gt => some .gt
  | _, _ => none

private theorem composeOrder_sound {outer inner order : Comparison} {x middle y a b : Int}
    (selected : composeOrder outer inner = some order)
    (first : compare outer x (middle + a) = true)
    (second : compare inner middle (y + b) = true) :
    compare order x (y + (a + b)) = true := by
  cases outer <;> cases inner <;> simp [composeOrder] at selected <;> try contradiction
  all_goals
    subst order
    simp [compare, RelationalGuards.compare] at first second ⊢
    omega

private def argumentName (name : Name) : Name :=
  ⟨name.text ++ "#argument", name.position⟩

private def composeFact (name intermediate : Name) (post inner : Predicate) : Option Predicate := do
  let original ← inner.parameter
  guard (inner.subject.text == intermediate.text &&
    inner.subjectPath.map Name.text == (post.field.toList ++ post.fieldTail).map Name.text && original.text != name.text && original.text != intermediate.text)
  let comparison ← composeOrder post.comparison inner.comparison
  return { inner with subject := name, subjectPath := post.subjectPath, comparison, relationShift := post.relationShift + inner.relationShift }

private def nestedArgument (file : File) (g : FnDecl) (args : List Value)
    (post : Predicate) : Option Value := do
  guard (post.offsets.isEmpty && post.fields.isNone && post.sumField.isNone && post.addend.isNone &&
    post.subject.text == "result")
  let input ← post.parameter
  let (param, value) ← (g.params.zip args).find? (·.1.name.text == input.text)
  let ty ← followParts file param.type.text (post.field.toList ++ post.fieldTail)
  guard (followParts file g.result.text post.subjectPath == some ty && intBacked file ty && input.text != "result")
  return value

private def transferFacts (file : File) (g : FnDecl) (args : List Value) (scope : Scope)
    (records : RecordScope) (assumptions : List Predicate) (children : BindingFacts)
    (localName : Name) (post : Predicate) : List Predicate :=
  match transfer file g args records.guards localName post with
  | some fact => [fact]
  | none =>
    match nestedArgument file g args post with
    | some value =>
      let name := argumentName localName
      (children scope records assumptions name value).filterMap (composeFact localName name post)
    | none => []

private def bindingFactsAt (file : File) (claims : ClaimCheck) : Nat → BindingFacts
  | 0 => fun _ _ _ _ _ => []
  | depth + 1 => fun scope records assumptions localName value =>
    (do
      let (key, args) ← callParts value
      let g ← file.fnNamed? key
      let children := bindingFactsAt file claims depth
      guard (ready file children scope records assumptions key args g)
      return (checkedComparisons file claims g).flatMap
        (transferFacts file g args scope records assumptions children localName)
      : Option (List Predicate)).getD []

mutual
private def callDepth : Value → Nat
  | .call _ args => 1 + argumentDepth args
  | .method receiver _ args _ => 1 + max (callDepth receiver) (argumentDepth args)
  | _ => 0
termination_by v => sizeOf v

private def argumentDepth : List Value → Nat
  | [] => 0
  | value :: rest => max (callDepth value) (argumentDepth rest)
termination_by args => sizeOf args
end

/-- Follow nested call arguments to the original visible input. -/
def bindingFacts (file : File) (claims : ClaimCheck) : BindingFacts :=
  fun scope records assumptions name value =>
    bindingFactsAt file claims (callDepth value) scope records assumptions name value

/-- A call whose requirements passed supplies its checked comparisons in the
callee's own parameter environment. The transfer proof below changes environments. -/
def CalleeComparisons (file : File) (claims : ClaimCheck) : Prop :=
  ∀ {depth scope records assumptions key args g env types rs r},
    GuardModels records.guards env →
    file.fnNamed? key = some g →
    ready file (bindingFactsAt file claims depth) scope records assumptions key args g = true →
    SourceEvaluatesArgs file true env args types rs →
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
    ∀ post ∈ checkedComparisons file claims g, post.subject.text = "result" →
      holds (("result", r) :: bindParams g.params rs) post = true

/-- Whether a call's requirements pass, so that what its function guarantees may be used. -/
def callReady (file : File) (claims : ClaimCheck) (scope : Scope) (records : RecordScope)
    (assumptions : List Predicate) (key : String) (args : List Value) (g : FnDecl) : Bool :=
  ready file (bindingFactsAt file claims (argumentDepth args)) scope records assumptions key args g

theorem callReady_comparisons {file : File} {claims : ClaimCheck} (contracts : CalleeComparisons file claims)
    {scope records assumptions key args g env types rs r} (guards : GuardModels records.guards env)
    (found : file.fnNamed? key = some g) (passed : callReady file claims scope records assumptions key args g = true)
    (evaluated : SourceEvaluatesArgs file true env args types rs)
    (body : SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r) :
    ∀ post ∈ checkedComparisons file claims g, post.subject.text = "result" →
      holds (("result", r) :: bindParams g.params rs) post = true :=
  contracts guards found passed evaluated body

/-- The types a call's arguments are read at. A method's receiver has the type it is called on. -/
def callTypes (g : FnDecl) : Value → List String
  | .method _ _ _ type => type :: (g.params.drop 1).map (·.type.text)
  | _ => g.params.map (·.type.text)

/-- The argument for a parameter, with the type it is read at. -/
def argumentFor (name : String) : List ParamDecl → List String → List Value → Option (Value × String)
  | p :: params, type :: types, arg :: args =>
    if name == p.name.text then some (arg, type) else argumentFor name params types args
  | _, _, _ => none

theorem argumentFor_sound {file : File} {env : Env} {name type : String} {arg : Value} :
    ∀ {params : List ParamDecl} {types : List String} {args : List Value} {values : List Result},
      SourceEvaluatesArgs file true env args types values → argumentFor name params types args = some (arg, type) →
      ∃ a, (bindParams params values).lookup name = some a ∧ SourceEvaluates file true env arg type a
  | [], _, _, _, _, found => by simp [argumentFor] at found
  | _ :: _, _, _, _, .nil, found => by simp [argumentFor] at found
  | p :: _, _, _, _, .cons first rest, found => by
    simp only [argumentFor] at found
    split at found
    · rename_i same
      cases found
      exact ⟨_, by simp [bindParams, List.lookup_cons, same], first⟩
    · rename_i other
      obtain ⟨a, lookup, ev⟩ := argumentFor_sound rest found
      exact ⟨a, by simpa [bindParams, List.lookup_cons, other] using lookup, ev⟩

/-- A call that returns has run its function on its arguments' values. -/
theorem call_runs {file : File} {env : Env} {value : Value} {key type : String} {args : List Value} {g : FnDecl}
    {r : Result} (call : callParts value = some (key, args)) (found : file.fnNamed? key = some g)
    (ev : SourceEvaluates file true env value type r) :
    ∃ rs, SourceEvaluatesArgs file true env args (callTypes g value) rs ∧
      SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r := by
  cases value <;> simp only [callParts, Option.some.injEq, Prod.mk.injEq] at call <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := call
  · cases ev with
    | call named args body => rw [found] at named; cases named; exact ⟨_, args, body⟩
  · cases ev with
    | method named _ receiver args body => rw [found] at named; cases named; exact ⟨_, .cons receiver args, body⟩

private theorem argumentBinding {file : File} {env : Env} {input : Name} :
    ∀ {params : List ParamDecl} {args types vals p v},
      SourceEvaluatesArgs file true env args types vals →
      (params.zip args).find? (·.1.name.text == input.text) = some (p, v) →
      ∃ a ty, (bindParams params vals).lookup input.text = some a ∧
        SourceEvaluates file true env v ty a
  | [], _, _, _, _, _, _, found => by simp at found
  | p₀ :: ps, _, _, _, _, _, .cons first rest, found => by
    simp only [List.zip_cons_cons, List.find?_cons] at found
    split at found
    · rename_i same
      cases found
      have eq : input.text == p₀.name.text := by simpa [BEq.comm] using same
      exact ⟨_, _, by simp [bindParams, List.lookup_cons, eq], first⟩
    · rename_i other
      obtain ⟨a, ty, lookup, ev⟩ := argumentBinding rest found
      have neq : (input.text == p₀.name.text) = false := by simpa [BEq.comm] using other
      exact ⟨a, ty, by simpa [bindParams, List.lookup_cons, neq] using lookup, ev⟩

private theorem project_append {r a : Result} {parts : List Name} (tail : List Name)
    (h : r.project parts = some a) : r.project (parts ++ tail) = a.project tail := by
  induction parts generalizing r with
  | nil => simp [Result.project] at h; subst r; rfl
  | cons p ps ih =>
    cases r <;> simp only [List.cons_append, Result.project] at h ⊢ <;> try contradiction
    all_goals
      repeat' split at h <;> simp_all only [↓reduceIte] <;> try contradiction
      all_goals first | rfl | apply ih; assumption

private theorem transfer_sound {file : File} {g : FnDecl} {env : Env} {args : List Value}
    {types : List String} {vals : List Result} {guards : GuardScope} {n : Name} {post fact : Predicate} {r : Result}
    (modeled : GuardModels guards env)
    (evaluated : SourceEvaluatesArgs file true env args types vals)
    (selected : transfer file g args guards n post = some fact)
    (contract : post.subject.text = "result" → holds (("result", r) :: bindParams g.params vals) post = true) :
    holds ((n.text, r) :: env) fact = true := by
  unfold transfer at selected
  simp only [Option.bind_eq_bind, Option.pure_def, guard] at selected
  split at selected <;> try contradiction
  rename_i first
  simp only [Option.bind_some] at selected
  obtain ⟨input, parameter, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨pair, pairFound, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨p, v⟩ := pair
  cases v <;> try contradiction
  rename_i root path
  obtain ⟨ty, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  split at selected <;> try contradiction
  rename_i typed
  simp only [Option.bind_some, Option.some.injEq] at selected
  subst fact
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at first typed
  obtain ⟨⟨⟨⟨_, visible⟩, different⟩, inputDifferent⟩, _⟩ := typed
  obtain ⟨localTy, seen⟩ := Option.isSome_iff_exists.mp visible
  obtain ⟨base, lookup⟩ := modeled root.text localTy seen
  obtain ⟨arg, _, bound, ev⟩ := argumentBinding evaluated pairFound
  have truth := contract first.2
  have neq := beq_eq_false_iff_ne.mpr inputDifferent
  simp only [holds, first.2, List.lookup_cons, beq_self_eq_true, neq, parameter, bound,
    Option.bind_eq_bind, Option.bind_some] at truth
  cases part : r.project post.subjectPath <;> rw [part] at truth <;> try contradiction
  rename_i number
  cases number <;> try contradiction
  rename_i x
  simp only [Option.bind_some] at truth
  cases read : arg.project (post.field.toList ++ post.fieldTail) <;> rw [read] at truth <;> try contradiction
  rename_i result
  cases result <;> try contradiction
  rename_i y
  have projected : base.project (path ++ (post.field.toList ++ post.fieldTail)) = some (.number y) := by
    cases ev with
    | tagAlone _ =>
      cases fields : post.field.toList ++ post.fieldTail <;> simp [Result.project, fields] at read
    | param _ actual atPath _ =>
      rw [lookup] at actual
      cases actual
      exact (project_append _ atPath).trans read
    | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
  exact boundComparison_holds different part lookup projected truth

private theorem nestedArgument_details {file : File} {g : FnDecl} {args : List Value}
    {post : Predicate} {value : Value} (selected : nestedArgument file g args post = some value) :
    ∃ input param, post.subject.text = "result" ∧ post.parameter = some input ∧ input.text ≠ "result" ∧
      (g.params.zip args).find? (·.1.name.text == input.text) = some (param, value) := by
  unfold nestedArgument at selected
  simp only [Option.bind_eq_bind, Option.pure_def, guard] at selected
  split at selected <;> try contradiction
  rename_i eligible
  simp only [Option.bind_some] at selected
  obtain ⟨input, named, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨⟨param, arg⟩, found, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨ty, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  split at selected <;> try contradiction
  rename_i typed
  simp only [Option.bind_some, Option.some.injEq] at selected
  subst value
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at eligible typed
  exact ⟨input, param, eligible.2, named, typed.2, found⟩

private theorem composeFact_sound {env : Env} {name intermediate : Name} {post inner fact : Predicate}
    {r arg : Result} {x middle : Int} (selected : composeFact name intermediate post inner = some fact)
    (part : r.project post.subjectPath = some (.number x))
    (argument : arg.project (post.field.toList ++ post.fieldTail) = some (.number middle))
    (outer : compare post.comparison x (middle + post.relationShift) = true)
    (innerHolds : holds ((intermediate.text, arg) :: env) inner = true) :
    holds ((name.text, r) :: env) fact = true := by
  unfold composeFact at selected
  simp only [Option.bind_eq_bind, Option.pure_def, guard] at selected
  obtain ⟨original, parameter, selected⟩ := Option.bind_eq_some_iff.mp selected
  split at selected <;> try contradiction
  rename_i names
  simp only [Option.bind_some] at selected
  obtain ⟨comparison, composed, equal⟩ := Option.bind_eq_some_iff.mp selected
  cases equal
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at names
  obtain ⟨⟨⟨subject, path⟩, distinct⟩, different⟩ := names
  have prior := beq_eq_false_iff_ne.mpr different
  have next := beq_eq_false_iff_ne.mpr distinct
  have middlePart := (projectNames path).trans argument
  cases lookup : env.lookup original.text with
  | none => simp [holds, parameter, subject, middlePart, List.lookup_cons, prior, lookup] at innerHolds
  | some root =>
    cases projected : root.project (inner.field.toList ++ inner.fieldTail) with
    | none => simp [holds, parameter, subject, middlePart, List.lookup_cons, prior, lookup, projected] at innerHolds
    | some result =>
      cases result <;>
        simp [holds, parameter, subject, middlePart, List.lookup_cons, prior, lookup, projected] at innerHolds
      have final := composeOrder_sound composed outer innerHolds
      simpa [holds, parameter, part, List.lookup_cons, next, lookup, projected] using final

private def ChildrenModeled (file : File) (children : BindingFacts) (scope : Scope) (records : RecordScope)
    (assumptions : List Predicate) (env : Env) : Prop :=
  ∀ {name value ty r}, SourceEvaluates file true env value ty r →
    ∀ fact ∈ children scope records assumptions name value, holds ((name.text, r) :: env) fact = true

private theorem transferFacts_sound {file : File} {g : FnDecl} {env : Env} {args : List Value}
    {types : List String} {vals : List Result} {scope : Scope} {records : RecordScope}
    {assumptions : List Predicate} {children : BindingFacts} {n : Name} {post fact : Predicate} {r : Result}
    (modeled : GuardModels records.guards env)
    (evaluated : SourceEvaluatesArgs file true env args types vals)
    (modeledChildren : ChildrenModeled file children scope records assumptions env)
    (selected : fact ∈ transferFacts file g args scope records assumptions children n post)
    (contract : post.subject.text = "result" → holds (("result", r) :: bindParams g.params vals) post = true) :
    holds ((n.text, r) :: env) fact = true := by
  unfold transferFacts at selected
  split at selected
  · rename_i transferred
    cases List.mem_singleton.mp selected
    exact transfer_sound modeled evaluated transferred contract
  · split at selected
    · rename_i nested
      obtain ⟨input, param, resultName, named, distinct, found⟩ := nestedArgument_details nested
      obtain ⟨arg, _, bound, ev⟩ := argumentBinding evaluated found
      obtain ⟨inner, available, composed⟩ := List.mem_filterMap.mp selected
      have innerHolds := modeledChildren ev inner available
      have outerHolds := contract resultName
      have different := beq_eq_false_iff_ne.mpr distinct
      simp only [holds, resultName, named, different, bound, List.lookup_cons, beq_self_eq_true,
        Option.bind_eq_bind, Option.bind_some] at outerHolds
      cases part : r.project post.subjectPath <;> rw [part] at outerHolds <;> try contradiction
      rename_i number
      cases number <;> try contradiction
      simp only [Option.bind_some] at outerHolds
      cases argument : arg.project (post.field.toList ++ post.fieldTail) <;> rw [argument] at outerHolds <;> try contradiction
      rename_i number
      cases number <;> try contradiction
      exact composeFact_sound composed part argument (by simpa using outerHolds) innerHolds
    · contradiction

private theorem bindingFacts_for_call {file : File} {claims : ClaimCheck} {depth : Nat} {scope records assumptions n value}
    {env : Env} {r : Result} {key : String} {args : List Value} {g : FnDecl} {types : List String} {rs : List Result}
    (models : GuardModels records.guards env) (contracts : CalleeComparisons file claims)
    (children : ChildrenModeled file (bindingFactsAt file claims depth) scope records assumptions env)
    (call : callParts value = some (key, args)) (found : file.fnNamed? key = some g)
    (evaluated : SourceEvaluatesArgs file true env args types rs)
    (body : SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r)
    {fact : Predicate} (member : fact ∈ bindingFactsAt file claims (depth + 1) scope records assumptions n value) :
    holds ((n.text, r) :: env) fact = true := by
  simp only [bindingFactsAt, call, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def, guard] at member
  split at member
  · rename_i passed
    simp only [Option.bind_some, Option.getD_some, List.mem_flatMap] at member
    obtain ⟨post, checked, transferred⟩ := member
    exact transferFacts_sound models evaluated children transferred (contracts models found passed evaluated body post checked)
  · change fact ∈ ([] : List Predicate) at member
    contradiction

private theorem bindingFactsAt_sound {file : File} {claims : ClaimCheck} {scope records assumptions}
    {env : Env} (models : GuardModels records.guards env) (contracts : CalleeComparisons file claims) :
    ∀ depth, ChildrenModeled file (bindingFactsAt file claims depth) scope records assumptions env
  | 0, _, _, _, _, _, _, member => by simp [bindingFactsAt] at member
  | depth + 1, n, value, ty, r, ev, fact, member => by
    have children : ChildrenModeled file (bindingFactsAt file claims depth) scope records assumptions env :=
      bindingFactsAt_sound models contracts depth
    cases value <;> try solve | simp [bindingFactsAt, callParts] at member
    case call =>
      cases ev with
      | call found args body => exact bindingFacts_for_call models contracts children rfl found args body member
    case method =>
      cases ev with
      | method found nonempty receiver args body =>
        exact bindingFacts_for_call models contracts children rfl found (.cons receiver args) body member

theorem bindingFacts_sound {file : File} {claims : ClaimCheck} {scope records assumptions n value ty}
    {env : Env} {r : Result} (models : GuardModels records.guards env)
    (contracts : CalleeComparisons file claims) (ev : SourceEvaluates file true env value ty r)
    {fact : Predicate} (member : fact ∈ bindingFacts file claims scope records assumptions n value) :
    holds ((n.text, r) :: env) fact = true :=
  bindingFactsAt_sound models contracts (callDepth value) ev fact member

def CallSite.withDirect (o : CallSite) (file : File) (claims : ClaimCheck) : CallSite :=
  o.withFacts (bindingFacts file claims)

theorem CallSite.withDirect_sound {file : File} {claims : ClaimCheck} {o : CallSite} {env : Env} {r : Result}
    (guards : GuardModels o.records.guards env) (contracts : CalleeComparisons file claims)
    (ev : SourceEvaluates file true env o.lhs o.lty r) : (o.withDirect file claims).DirectModels env r := by
  intro fact member _
  exact bindingFacts_sound guards contracts ev member

def sites (file : File) (claims : ClaimCheck := fun _ _ => false) : List CallSite :=
  if file.fns.all (·.relations.isEmpty) then [] else
  walkFileValuesWithBindings file {
    onValue := fun scope records assumptions v =>
      match callParts v with
      | some (key, args) => (sitesAt file scope records assumptions key args).map (fun o => o.withDirect file claims)
      | none => []
    onBinding := bindingFacts file claims }

private def failure (file : File) (o : CallSite) : Option Error :=
  if passes file o then none else
    let field := (o.rule.field.map (fun n => "." ++ n.text)).getD ""
    let rule := describe { o.rule with field := none } ++ field
    some { id := .K4, position := o.lhs.position, found := .text (firstToken o.lhs)
           message := s!"cannot establish `{rule}` for `{o.fn}`"
           fix := "pass arguments whose bounds or branch guards establish the comparison" }

def errors (file : File) (claims : ClaimCheck := fun _ _ => false) : List Error :=
  if file.fns.all (·.relations.isEmpty) then [] else
    (file.fns.flatMap fun f => f.relations.filterMap fun c =>
      if valid file f c then none else some {
        id := ErrorId.K2, position := c.position, found := Found.text (c.parameter.map (·.text) |>.getD "")
        message := s!"invalid relational requirement of `{f.name.text}`"
        fix := "compare distinct parameters of the same integer-backed type in a pure function" }) ++
    (sites file claims).filterMap (failure file)

theorem accepted {file : File} {claims : ClaimCheck} (clean : errors file claims = []) {o : CallSite}
    (present : o ∈ sites file claims) : passes file o = true := by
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
        have mem : err ∈ (sites file claims).filterMap (failure file) :=
          List.mem_filterMap.mpr ⟨o, present, h⟩
        rw [noFailures] at mem
        contradiction

end Buttermilk.Verification.Relations
