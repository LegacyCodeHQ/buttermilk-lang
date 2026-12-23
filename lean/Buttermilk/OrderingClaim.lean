import Buttermilk.Relations

/-! A pure conditional return can exclude a choice under an order on input paths.
The checker uses order and known choices to discard unreachable arms and checks
every arm it cannot discard. -/

namespace Buttermilk.Verification.OrderingClaim

open RelationalGuards

structure TagGuard where
  head : Name
  parts : List Name
  tag : Name

def TagGuard.condition (guard : TagGuard) : Condition :=
  .compare (.path guard.head guard.parts) .eq (.path guard.tag [])

structure Rule where
  left : Name
  leftParts : List Name
  order : Comparison
  right : Name
  rightParts : List Name
  excluded : Name

private def numericRule? (c : Claim) : Option Rule :=
  match c.given, c.holds with
  | some (.compare (.path left ls) order (.path right rs)),
      .compare (.path result []) .ne (.path excluded []) =>
    if result.text == "result" && left.text != "result" && right.text != "result" && excluded.text != "result" then
      match order with
      | .lt | .le | .gt | .ge | .eq => some ⟨left, ls, order, right, rs, excluded⟩
      | _ => none
    else none
  | _, _ => none

private theorem numericRule?_details {c : Claim} {q : Rule} (known : numericRule? c = some q) :
    c.given = some (.compare (.path q.left q.leftParts) q.order (.path q.right q.rightParts)) ∧
    (∃ result, c.holds = .compare (.path result []) .ne (.path q.excluded []) ∧ result.text = "result") ∧
    q.left.text ≠ "result" ∧ q.right.text ≠ "result" ∧ q.excluded.text ≠ "result" := by
  unfold numericRule? at known
  split at known <;> try contradiction
  rename_i left ls order right rs result excluded g h
  split at known <;> try contradiction
  rename_i names
  cases order <;> simp at known <;> subst q <;>
    simp_all [Bool.and_eq_true, beq_iff_eq]

structure GuardedRule where
  numeric : Rule
  tag : Option TagGuard := none
  tagFirst : Bool := false
  second : Option Rule := none

def Rule.condition (q : Rule) : Condition :=
  .compare (.path q.left q.leftParts) q.order (.path q.right q.rightParts)

def GuardedRule.orderCondition (q : GuardedRule) : Condition :=
  match q.second with
  | none => q.numeric.condition
  | some other => .both q.numeric.condition other.condition

def GuardedRule.condition (q : GuardedRule) : Condition :=
  match q.tag with
  | none => q.orderCondition
  | some tag => if q.tagFirst then .both tag.condition q.orderCondition
    else .both q.orderCondition tag.condition

private def tagGuard? (f : FnDecl) : Condition → Option TagGuard
  | .compare (.path head parts) .eq (.path tag []) =>
    if head.text != "result" && tag.text != "result" &&
      !f.params.any (·.name.text == tag.text) then some ⟨head, parts, tag⟩ else none
  | _ => none

private theorem tagGuard?_details {f : FnDecl} {condition : Condition} {tag : TagGuard}
    (known : tagGuard? f condition = some tag) :
    condition = tag.condition ∧ tag.head.text ≠ "result" ∧ tag.tag.text ≠ "result" ∧
      f.params.any (·.name.text == tag.tag.text) = false := by
  unfold tagGuard? at known
  split at known <;> try contradiction
  rename_i head parts name h
  split at known <;> try contradiction
  rename_i names
  cases known
  simpa [TagGuard.condition, Bool.and_eq_true, and_assoc] using names

private def mixed? (f : FnDecl) (c : Claim) (number tag : Condition) (tagFirst : Bool) : Option GuardedRule := do
  let choice ← tagGuard? f tag
  let numeric ← numericRule? { c with given := some number }
  return { numeric, tag := some choice, tagFirst }

private def pair? (c : Claim) (left right : Condition) : Option GuardedRule := do
  let numeric ← numericRule? { c with given := some left }
  let second ← numericRule? { c with given := some right }
  return { numeric, second := some second }

def rule? (f : FnDecl) (c : Claim) : Option GuardedRule :=
  match c.given with
  | some (.both l r) =>
    ((mixed? f c l r false).orElse fun _ => mixed? f c r l true).orElse fun _ => pair? c l r
  | _ => (numericRule? c).map fun q => { numeric := q }

private theorem mixed?_details {f : FnDecl} {c : Claim} {number tag : Condition} {tagFirst : Bool}
    {q : GuardedRule} (known : mixed? f c number tag tagFirst = some q) :
    ∃ choice, q.tag = some choice ∧ tag = choice.condition ∧ number = q.numeric.condition ∧
      q.tagFirst = tagFirst ∧ q.second = none ∧
      (∃ result, c.holds = .compare (.path result []) .ne (.path q.numeric.excluded []) ∧ result.text = "result") ∧
      q.numeric.left.text ≠ "result" ∧ q.numeric.right.text ≠ "result" ∧ q.numeric.excluded.text ≠ "result" ∧
      choice.head.text ≠ "result" ∧ choice.tag.text ≠ "result" ∧
      f.params.any (·.name.text == choice.tag.text) = false := by
  unfold mixed? at known
  obtain ⟨choice, found, known⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨numeric, parsed, same⟩ := Option.bind_eq_some_iff.mp known
  cases same
  obtain ⟨tagEq, headName, tagName, unbound⟩ := tagGuard?_details found
  obtain ⟨numberEq, goal, leftName, rightName, excludedName⟩ := numericRule?_details parsed
  exact ⟨choice, rfl, tagEq, by simpa [Rule.condition] using numberEq, rfl, rfl,
    goal, leftName, rightName, excludedName, headName, tagName, unbound⟩

private theorem pair?_details {c : Claim} {left right : Condition} {q : GuardedRule}
    (known : pair? c left right = some q) :
    Condition.both left right = q.condition ∧
    (∃ result, c.holds = .compare (.path result []) .ne (.path q.numeric.excluded []) ∧ result.text = "result") ∧
    q.numeric.left.text ≠ "result" ∧ q.numeric.right.text ≠ "result" ∧ q.numeric.excluded.text ≠ "result" ∧
    q.tag = none ∧ (∀ other ∈ q.second, other.left.text ≠ "result" ∧ other.right.text ≠ "result") := by
  unfold pair? at known
  obtain ⟨numeric, first, known⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨second, next, same⟩ := Option.bind_eq_some_iff.mp known
  cases same
  obtain ⟨leftEq, goal, leftName, rightName, excluded⟩ := numericRule?_details first
  obtain ⟨rightEq, _, secondLeftName, secondRightName, _⟩ := numericRule?_details next
  refine ⟨?_, goal, leftName, rightName, excluded, rfl, ?_⟩
  · simp [GuardedRule.condition, GuardedRule.orderCondition, Rule.condition]
    exact ⟨Option.some.inj leftEq, Option.some.inj rightEq⟩
  · intro other member
    simp at member
    subst other
    exact ⟨secondLeftName, secondRightName⟩

theorem rule?_details {f : FnDecl} {c : Claim} {q : GuardedRule} (known : rule? f c = some q) :
    c.given = some q.condition ∧
    (∃ result, c.holds = .compare (.path result []) .ne (.path q.numeric.excluded []) ∧ result.text = "result") ∧
    q.numeric.left.text ≠ "result" ∧ q.numeric.right.text ≠ "result" ∧ q.numeric.excluded.text ≠ "result" ∧
    (∀ choice ∈ q.tag, choice.head.text ≠ "result" ∧ choice.tag.text ≠ "result" ∧
      f.params.any (·.name.text == choice.tag.text) = false) ∧
    (∀ other ∈ q.second, other.left.text ≠ "result" ∧ other.right.text ≠ "result") := by
  unfold rule? at known
  split at known
  · rename_i l r given
    cases first : mixed? f c l r false with
    | some q' =>
      simp [first] at known
      subst q'
      obtain ⟨tag, found, tagEq, numberEq, first, noSecond, goal, left, right, excluded, head, label, unbound⟩ :=
        mixed?_details first
      refine ⟨?_, goal, left, right, excluded, ?_, by simp [noSecond]⟩
      · simp [given, GuardedRule.condition, GuardedRule.orderCondition, found, first, noSecond, tagEq, numberEq]
      · intro choice member
        simp [found] at member
        subst choice
        exact ⟨head, label, unbound⟩
    | none =>
      cases swapped : mixed? f c r l true with
      | some q' =>
        simp [first, swapped] at known
        subst q'
        obtain ⟨tag, found, tagEq, numberEq, first, noSecond, goal, left, right, excluded, head, label, unbound⟩ :=
          mixed?_details swapped
        refine ⟨?_, goal, left, right, excluded, ?_, by simp [noSecond]⟩
        · simp [given, GuardedRule.condition, GuardedRule.orderCondition, found, first, noSecond, tagEq, numberEq]
        · intro choice member
          simp [found] at member
          subst choice
          exact ⟨head, label, unbound⟩
      | none =>
        simp [first, swapped] at known
        obtain ⟨condition, goal, left, right, excluded, noTag, second⟩ := pair?_details known
        exact ⟨by simp [given, condition], goal, left, right, excluded, by simp [noTag], second⟩
  · obtain ⟨numeric, parsed, same⟩ := Option.map_eq_some_iff.mp known
    cases same
    obtain ⟨given, goal, left, right, excluded⟩ := numericRule?_details parsed
    exact ⟨given, goal, left, right, excluded, by simp, by simp⟩

def inputType (file : File) (params : List ParamDecl) (n : Name) (parts : List Name) : Option String := do
  let param ← params.find? (·.name.text == n.text)
  followParts file param.type.text parts

def Rule.valid (q : Rule) (file : File) (f : FnDecl) : Bool :=
  (inputType file f.params q.left q.leftParts).any (intBacked file) &&
    (inputType file f.params q.right q.rightParts).any (intBacked file) &&
    !f.params.any (·.name.text == q.excluded.text) &&
    (choiceOf? file f.result.text q.excluded.text).any (·.parts.isEmpty)

def TagGuard.valid (tag : TagGuard) (file : File) (f : FnDecl) : Bool :=
  (inputType file f.params tag.head tag.parts).any fun ty =>
    (choiceOf? file ty tag.tag.text).any (·.parts.isEmpty)

def GuardedRule.valid (q : GuardedRule) (file : File) (f : FnDecl) : Bool :=
  q.numeric.valid file f && q.tag.all (·.valid file f) && q.second.all (·.valid file f)

def path (head : Name) (parts : List Name) : Path := ⟨head.text, parts.map Name.text⟩

private def initial (q : Rule) : State :=
  let a := path q.left q.leftParts
  let b := path q.right q.rightParts
  match q.order with
  | .lt => { edges := [⟨a, b, true⟩] }
  | .le => { edges := [⟨a, b, false⟩] }
  | .gt => { edges := [⟨b, a, true⟩] }
  | .ge => { edges := [⟨b, a, false⟩] }
  | .eq => { edges := [⟨a, b, false⟩, ⟨b, a, false⟩] }
  | .ne => {}

private theorem initial_sound {q : Rule} {env : Env} {a b : Int}
    (left : (path q.left q.leftParts).read env = some (.number a))
    (right : (path q.right q.rightParts).read env = some (.number b))
    (ordered : compare q.order a b = true) : RelationalGuards.Models (initial q) env := by
  constructor
  · intro edge member
    cases h : q.order <;> simp [initial, h] at member
    case eq =>
      rcases member with same | flipped <;> subst edge <;>
        simp [Edge.holds, RelationalGuards.ordered, left, right, RelationalGuards.compare, h] at * <;> omega
    all_goals subst edge <;>
      simp [Edge.holds, RelationalGuards.ordered, left, right, RelationalGuards.compare, h] at * <;> assumption
  · intro _ _ member
    cases h : q.order <;> simp [initial, h] at member

def Rule.holds (q : Rule) (env : Env) : Prop :=
  ∃ a b, (path q.left q.leftParts).read env = some (.number a) ∧
    (path q.right q.rightParts).read env = some (.number b) ∧ compare q.order a b = true

private def GuardedRule.initialOrders (q : GuardedRule) : State :=
  { edges := (initial q.numeric).edges ++ (q.second.map fun other => (initial other).edges).getD [] }

private theorem initialOrders_sound {q : GuardedRule} {env : Env}
    (numeric : q.numeric.holds env) (second : ∀ other ∈ q.second, other.holds env) :
    RelationalGuards.Models q.initialOrders env := by
  obtain ⟨a, b, left, right, order⟩ := numeric
  have primary := (initial_sound left right order).1
  constructor
  · intro edge member
    rcases List.mem_append.mp member with first | other
    · exact primary edge first
    · cases found : q.second with
      | none => simp [found] at other
      | some comparison =>
        obtain ⟨x, y, start, finish, holds⟩ := second comparison (by simp [found])
        exact (initial_sound start finish holds).1 edge (by simpa [found] using other)
  · simp [AliasModels, GuardedRule.initialOrders]

private def branchOrder (op : Op) (taken : Bool) : Option Comparison :=
  match op, taken with
  | .less, true | .greaterEqual, false => some .lt
  | .lessEqual, true | .greater, false => some .le
  | .greater, true | .lessEqual, false => some .gt
  | .greaterEqual, true | .less, false => some .ge
  | _, _ => none

private def selects (file : File) (ty : String) (state : State) (op : Op) (taken : Bool)
    (left right : Value) : Bool :=
  match left, right, branchOrder op taken with
  | .path a ls, .path b rs, some relation =>
    (choiceOf? file ty a.text).isNone && (choiceOf? file ty b.text).isNone &&
      RelationalGuards.proves state (path a ls) (path b rs) relation
  | _, _, _ => false

private theorem branchOrder_sound {op : Op} {taken : Bool} {relation : Comparison} {a b : Int}
    (found : branchOrder op taken = some relation) (holds : compare relation a b = true) :
    op.test (.number a) (.number b) = taken := by
  cases op <;> cases taken <;> simp [branchOrder] at found <;>
    subst relation <;> simp [RelationalGuards.compare, Op.test] at * <;> omega

private theorem selects_sound {file : File} {ty : String} {state : State} {op : Op} {taken : Bool}
    {left right : Value} {env : Env} {a b : Result}
    (checked : selects file ty state op taken left right = true) (models : RelationalGuards.Models state env)
    (first : SourceEvaluates file true env left ty a) (second : SourceEvaluates file true env right ty b) :
    op.test a b = taken := by
  cases left <;> cases right <;> try simp [selects] at checked
  case path.path l ls r rs =>
    cases found : branchOrder op taken <;> simp [found] at checked
    obtain ⟨⟨leftChoice, rightChoice⟩, evidence⟩ := checked
    obtain ⟨x, y, seenLeft, seenRight, order⟩ := RelationalGuards.proves_sound models evidence
    have aEq := read_evaluated_path (suffix := []) leftChoice (by simpa [path] using seenLeft) first
    have bEq := read_evaluated_path (suffix := []) rightChoice (by simpa [path] using seenRight) second
    simp only [Result.project, Option.some.injEq] at aEq bEq
    subst a b
    exact branchOrder_sound found order

private structure Facts where
  ordered : State
  tag : Option TagGuard
  scope : GuardScope

def TagGuard.holds (tag : TagGuard) (env : Env) : Prop :=
  ∃ fields, (path tag.head tag.parts).read env = some (.tag tag.tag.text fields)

private def Facts.holds (facts : Facts) (env : Env) : Prop :=
  RelationalGuards.Models facts.ordered env ∧ GuardModels facts.scope env ∧
    ∀ tag ∈ facts.tag, tag.holds env

private def Facts.bind (facts : Facts) (file : File) (name ty : Name) (value : Value) : Facts :=
  { ordered := bindAlias file facts.scope facts.ordered name ty value
    tag := facts.tag.filter (·.head.text != name.text)
    scope := (name.text, ty.text) :: facts.scope }

private theorem Facts.bind_sound {facts : Facts} {file : File} {name ty : Name} {value : Value}
    {env : Env} {result : Result} (models : facts.holds env)
    (evaluated : SourceEvaluates file true env value ty.text result) :
    (facts.bind file name ty value).holds ((name.text, result) :: env) := by
  refine ⟨bindAlias_sound models.1 models.2.1 evaluated, models.2.1.bind _ _ _, ?_⟩
  intro tag member
  have kept := Option.mem_filter_iff.mp member
  obtain ⟨fields, seen⟩ := models.2.2 tag kept.1
  have distinct : tag.head.text ≠ name.text := by simpa using kept.2
  exact ⟨fields, by simpa [path, Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr distinct] using seen⟩

private def matchTag (facts : Facts) (subject : Name) : Option String :=
  facts.tag.bind fun guard =>
    if canonical facts.ordered ⟨subject.text, []⟩ == path guard.head guard.parts then
      some guard.tag.text
    else none

private theorem matchTag_sound {facts : Facts} {env : Env} {subject : Name} {tag : String}
    (models : facts.holds env) (selected : matchTag facts subject = some tag) :
    ∃ fields, env.lookup subject.text = some (.tag tag fields) := by
  obtain ⟨guard, present, matched⟩ := Option.bind_eq_some_iff.mp selected
  split at matched <;> try contradiction
  rename_i same
  cases matched
  obtain ⟨fields, seen⟩ := models.2.2 guard present
  have original := canonical_read models.1.2 ⟨subject.text, []⟩
  rw [beq_iff_eq.mp same, seen] at original
  exact ⟨fields, by simpa [Path.read, Path.names, Result.project] using original.symm⟩

private def check (q : Rule) (file : File) (resultType : String) (facts : Facts) :
    Nat → List Step → Value → Bool
  | fuel + 1, .bind name ty value :: rest, ret =>
    check q file resultType (facts.bind file name ty value) fuel rest ret
  | fuel + 1, [], .ifValue op left right ty yes no _ =>
    (selects file ty facts.ordered op.op false left right ||
      check q file resultType facts fuel (yes.steps.getD []) yes.result) &&
    (selects file ty facts.ordered op.op true left right ||
      check q file resultType facts fuel (no.steps.getD []) no.result)
  | fuel + 1, [], .matchValue subject _ arms _ =>
    let accepts := fun arm => check q file resultType facts fuel (arm.steps.getD []) arm.result
    match matchTag facts subject with
    | some tag => (arms.find? (·.tag.text == tag)).any accepts
    | none => arms.all accepts
  | _ + 1, [], .path tag [] =>
    tag.text != q.excluded.text && (choiceOf? file resultType tag.text).isSome
  | _, _, _ => false

private theorem check_sound (q : Rule) (file : File) (resultType : String) :
    ∀ fuel {facts : Facts} {steps : List Step} {value : Value} {env : Env} {result : Result},
      facts.holds env → check q file resultType facts fuel steps value = true →
      SourceEvaluatesBody file true env steps value resultType result → result ≠ .tag q.excluded.text []
  | 0, _, _, _, _, _, _, ok, _ => by simp [check] at ok
  | fuel + 1, facts, steps, value, env, result, modeled, ok, run => by
    cases steps with
    | cons head tail =>
      cases run with
      | bind first rest =>
        exact check_sound q file resultType fuel (Facts.bind_sound modeled first) (by simpa [check] using ok) rest
    | nil =>
      cases run with
      | ret evaluated =>
        cases value <;> try simp [check] at ok
        case path tag parts =>
          cases parts <;> simp [check] at ok
          obtain ⟨different, choice⟩ := ok
          obtain ⟨decl, declared⟩ := Option.isSome_iff_exists.mp choice
          cases evaluated with
          | tagAlone _ => simp [different]
          | param notTag _ _ _ => rw [notTag rfl] at declared; contradiction
          | value notTag _ _ _ _ _ => rw [notTag rfl] at declared; contradiction
        case ifValue op left right ty yes no pos =>
          try simp only [check, Bool.and_eq_true, Bool.or_eq_true] at ok
          cases evaluated with
          | ifValue _ first second branch =>
            split at branch
            · rcases ok.1 with impossible | safe
              · simp_all [selects_sound impossible modeled.1 first second]
              · exact check_sound q file resultType fuel modeled safe branch
            · rcases ok.2 with impossible | safe
              · simp_all [selects_sound impossible modeled.1 first second]
              · exact check_sound q file resultType fuel modeled safe branch
        case matchValue subject parts arms pos =>
          cases selected : matchTag facts subject with
          | none =>
            simp [selected] at ok
            cases evaluated with
            | matchLocal _ _ found branch | matchGlobal _ _ _ _ found branch =>
              exact check_sound q file resultType fuel modeled
                (ok _ (List.mem_of_find?_eq_some found)) branch
          | some tag =>
            simp [selected] at ok
            obtain ⟨_, lookup⟩ := matchTag_sound modeled selected
            cases evaluated with
            | matchGlobal _ missing _ _ _ _ => rw [lookup] at missing; contradiction
            | matchLocal _ seen found branch =>
              rw [seen] at lookup
              have same := (Result.tag.inj (Option.some.inj lookup)).1
              rw [← same, found] at ok
              exact check_sound q file resultType fuel modeled ok branch

def GuardedRule.proves (q : GuardedRule) (file : File) (f : FnDecl) : Bool :=
  check q.numeric file f.result.text ⟨q.initialOrders, q.tag, parameterGuards f.params⟩
    256 f.steps f.returnValue

theorem GuardedRule.proves_sound {q : GuardedRule} {file : File} {f : FnDecl} {args : List Result}
    {result : Result} (proof : q.proves file f = true)
    (inputs : ShapeArgs file args f.params)
    (numeric : q.numeric.holds (bindParams f.params args))
    (second : ∀ other ∈ q.second, other.holds (bindParams f.params args))
    (tag : ∀ guard ∈ q.tag, guard.holds (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text result) :
    result ≠ .tag q.numeric.excluded.text [] :=
  check_sound q.numeric file f.result.text 256
    ⟨initialOrders_sound numeric second, parameterGuards_sound inputs, tag⟩ proof run

theorem inputNumber {file : File} {f : FnDecl} {head : Name} {parts : List Name} {args : List Result}
    (listOK : ListOK file) (shape : ShapeArgs file args f.params)
    (checked : (inputType file f.params head parts).any (intBacked file) = true) :
    ∃ root n, (bindParams f.params args).lookup head.text = some root ∧ root.project parts = some (.number n) := by
  unfold inputType at checked
  cases found : f.params.find? (·.name.text == head.text) <;> simp [found] at checked
  rename_i param
  obtain ⟨r, seen, shaped⟩ := shapedParameter shape found
  cases follow : followParts file param.type.text parts <;> simp [follow] at checked
  obtain ⟨value, projected, typed⟩ := project_shape file listOK parts r _ _ shaped follow
  obtain ⟨n, rfl⟩ := integerShape checked typed
  exact ⟨r, n, seen, projected⟩

end Buttermilk.Verification.OrderingClaim
