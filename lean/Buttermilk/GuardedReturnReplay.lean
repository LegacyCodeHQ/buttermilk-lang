import Buttermilk.RankedRecordDrain

/-! A result tag can select the arm whose calls and returned fields must agree
with a pure helper. -/

namespace Buttermilk.Verification.GuardedReturnReplay

open RelationalGuards (Path pathOf)
open RankedRecordDrain (Env reads readArgs readArgs_sound)

private def Agree (scope : List String) (left right : Env) : Prop :=
  ∀ root ∈ scope, ∃ value, left.lookup root = some value ∧ right.lookup root = some value

private theorem Agree.bind {scope : List String} {left right : Env} (agree : Agree scope left right)
    (name : String) (value : Result) : Agree (name :: scope) ((name, value) :: left) ((name, value) :: right) := by
  intro root member
  by_cases equal : root = name
  · subst root
    exact ⟨value, by simp, by simp⟩
  · obtain ⟨found, first, second⟩ := agree root ((List.mem_cons.mp member).resolve_left equal)
    exact ⟨found, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr equal, first],
      by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr equal, second]⟩

private theorem Agree.skip {scope : List String} {left right : Env} (agree : Agree scope left right)
    {name : String} (fresh : name ∉ scope) (value : Result) : Agree scope ((name, value) :: left) right := by
  intro root member
  obtain ⟨found, first, second⟩ := agree root member
  have apart : root ≠ name := fun same => fresh (same ▸ member)
  exact ⟨found, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart, first], second⟩

private theorem Agree.reads {scope : List String} {left right : Env} (agree : Agree scope left right) :
    ∀ {paths : List Path}, (∀ path ∈ paths, path.root ∈ scope) → reads paths left = reads paths right := by
  intro paths
  induction paths with
  | nil => intro _; rfl
  | cons path tail ih =>
    intro members
    obtain ⟨value, first, second⟩ := agree path.root (members path (by simp))
    simp [RankedRecordDrain.reads, Path.read, first, second, ih (fun p member => members p (List.mem_cons_of_mem _ member))]

private theorem Agree.local {scope : List String} {left right : Env} (agree : Agree scope left right)
    {paths : List Path} (members : ∀ path ∈ paths, path.root ∈ scope) :
    (∀ path ∈ paths, (left.lookup path.root).isSome = true) ∧
      (∀ path ∈ paths, (right.lookup path.root).isSome = true) := by
  constructor <;> intro path member
  · obtain ⟨_, found, _⟩ := agree path.root (members path member)
    simp [found]
  · obtain ⟨_, _, found⟩ := agree path.root (members path member)
    simp [found]

private def rootsIn (scope : List String) (paths : List Path) : Bool :=
  paths.all fun path => scope.contains path.root

private theorem rootsIn_sound {scope : List String} {paths : List Path} (ok : rootsIn scope paths = true) :
    ∀ p ∈ paths, p.root ∈ scope := by
  simpa [rootsIn, List.all_eq_true] using ok

private theorem observeCall {file : File} {env : Env} {name : Name} {written : List Value}
    {fn : FnDecl} {paths : List Path} {ty : String} {out : Result}
    (named : file.fnNamed? name.text = some fn)
    (checked : readArgs file (fn.params.map (·.type.text)) written paths = true)
    (bound : ∀ path ∈ paths, (env.lookup path.root).isSome = true)
    (run : SourceEvaluates file true env (.call name written) ty out) :
    ∃ args, reads paths env = some args ∧
      SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text out := by
  cases run with
  | call found arguments executed =>
    rw [named] at found
    cases found
    exact ⟨_, readArgs_sound checked bound arguments, executed⟩

private def CallAgreement (file : File) (scope : List String) (left right : Value) : Prop :=
  ∀ {env other : Env} {ty otherTy : String} {a b : Result}, NoStoredDefinedOps file → Agree scope env other →
    SourceEvaluates file true env left ty a → SourceEvaluates file true other right otherTy b → a = b

private theorem calls_sound {file : File} {scope : List String} {left right : Name} {xs ys : List Value}
    {fn : FnDecl} {paths : List Path}
    (same : left.text = right.text) (named : file.fnNamed? left.text = some fn)
    (roots : rootsIn scope paths = true)
    (lhs : readArgs file (fn.params.map (·.type.text)) xs paths = true)
    (rhs : readArgs file (fn.params.map (·.type.text)) ys paths = true) :
    CallAgreement file scope (.call left xs) (.call right ys) := by
  intro env other ty otherTy a b nsd agree runsLeft runsRight
  have members := rootsIn_sound roots
  obtain ⟨leftBound, rightBound⟩ := agree.local members
  obtain ⟨first, readFirst, runFirst⟩ := observeCall named lhs leftBound runsLeft
  obtain ⟨second, readSecond, runSecond⟩ := observeCall (same ▸ named) rhs rightBound runsRight
  rw [agree.reads members, readSecond, Option.some.injEq] at readFirst
  cases readFirst
  exact body_deterministic nsd runFirst runSecond

private def calls (file : File) (scope : List String) :
    (left right : Value) → Option { _token : Unit // CallAgreement file scope left right }
  | .call left xs, .call right ys => do
    let fn ← (file.fnNamed? left.text).attach
    let paths ← xs.mapM pathOf
    if ok : left.text = right.text ∧ rootsIn scope paths = true ∧
        readArgs file (fn.val.params.map (·.type.text)) xs paths = true ∧
        readArgs file (fn.val.params.map (·.type.text)) ys paths = true then
      some ⟨(), calls_sound ok.1 fn.property ok.2.1 ok.2.2.1 ok.2.2.2⟩
    else none
  | _, _ => none

private def fieldNames (fields : List (Name × Value)) : List String :=
  fields.map fun field => field.1.text

private theorem fieldArgs {file : File} {env : Env} {fields : List (Name × Value)} {types : List String}
    {results : List (String × Result)} (run : SourceEvaluatesFields file true env fields types results)
    (arity : fields.length = types.length) :
    ∃ args, SourceEvaluatesArgs file true env (fields.map Prod.snd) types args ∧
      results = (fieldNames fields).zip args := by
  cases run with
  | nil =>
    cases types <;> simp at arity
    exact ⟨[], .nil, rfl⟩
  | cons head rest =>
    obtain ⟨_, tail, equal⟩ := fieldArgs rest (by simpa using arity)
    exact ⟨_, .cons head tail, by simp [fieldNames, equal]⟩
termination_by fields.length

private theorem argsArity {file : File} {types : List String} {values : List Value} {paths : List Path}
    (checked : readArgs file types values paths = true) : values.length = types.length := by
  induction paths generalizing types values with
  | nil => cases types <;> cases values <;> simp_all [readArgs]
  | cons first rest ih =>
    cases types with
    | nil => simp [readArgs] at checked
    | cons ty tys =>
      cases values with
      | nil => simp [readArgs] at checked
      | cons value vals =>
        cases value <;> simp only [readArgs, Bool.and_eq_true, Bool.false_eq_true] at checked
        case path =>
          simp [ih checked.2]

private def TagAgreement (file : File) (scope : List String) (type : String) (left right : Value) : Prop :=
  ∀ {env other : Env} {a b : Result}, Agree scope env other →
    SourceEvaluates file true env left type a → SourceEvaluates file true other right type b → a = b

private theorem tags_sound {file : File} {scope : List String} {type : String}
    {left right : Name} {xs ys : List (Name × Value)} {paths : List Path}
    (tag : left.text = right.text) (names : fieldNames xs = fieldNames ys)
    (roots : rootsIn scope paths = true)
    (lhs : readArgs file (file.choicePartTypes type left.text) (xs.map Prod.snd) paths = true)
    (rhs : readArgs file (file.choicePartTypes type left.text) (ys.map Prod.snd) paths = true) :
    TagAgreement file scope type (.tag left xs) (.tag right ys) := by
  intro env other a b agree first second
  have members := rootsIn_sound roots
  cases first with
  | tag firstFields =>
    cases second with
    | tag secondFields =>
      rw [← tag] at secondFields
      obtain ⟨argv, firstArgs, firstValues⟩ := fieldArgs firstFields (by simpa using argsArity lhs)
      obtain ⟨otherArgv, secondArgs, secondValues⟩ := fieldArgs secondFields (by simpa using argsArity rhs)
      obtain ⟨leftBound, rightBound⟩ := agree.local members
      have leftReads := readArgs_sound lhs leftBound firstArgs
      have rightReads := readArgs_sound rhs rightBound secondArgs
      rw [agree.reads members, rightReads, Option.some.injEq] at leftReads
      simp [firstValues, secondValues, names, tag, leftReads]

private def tags (file : File) (scope : List String) (type : String) :
    (left right : Value) → Option { _token : Unit // TagAgreement file scope type left right }
  | .tag left xs, .tag right ys => do
    let paths ← (xs.map Prod.snd).mapM pathOf
    let types := file.choicePartTypes type left.text
    if ok : left.text = right.text ∧ fieldNames xs = fieldNames ys ∧ rootsIn scope paths = true ∧
        readArgs file types (xs.map Prod.snd) paths = true ∧
        readArgs file types (ys.map Prod.snd) paths = true then
      some ⟨(), tags_sound ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2⟩
    else none
  | _, _ => none

private def BodyAgreement (file : File) (scope : List String) (type : String)
    (leftSteps rightSteps : List Step) (left right : Value) : Prop :=
  ∀ {env other : Env} {a b : Result}, NoStoredDefinedOps file → Agree scope env other →
    SourceEvaluatesBody file true env leftSteps left type a →
    SourceEvaluatesBody file true other rightSteps right type b → a = b

private theorem BodyAgreement.ret {file : File} {scope : List String} {type : String} {left right : Value}
    (done : TagAgreement file scope type left right) : BodyAgreement file scope type [] [] left right := by
  intro env other a b _ agree first second
  cases first with
  | ret first =>
    cases second with
    | ret second => exact done agree first second

private theorem BodyAgreement.bind {file : File} {scope : List String} {type : String}
    {leftSteps rightSteps : List Step} {left right first second : Value} {n m t u : Name}
    (same : n.text = m.text) (value : CallAgreement file scope first second)
    (tail : BodyAgreement file (n.text :: scope) type leftSteps rightSteps left right) :
    BodyAgreement file scope type (.bind n t first :: leftSteps) (.bind m u second :: rightSteps) left right := by
  intro env other a b nsd agree run1 run2
  cases run1 with
  | bind first rest1 =>
    cases run2 with
    | bind second rest2 =>
      have equal := value nsd agree first second
      rw [← same, ← equal] at rest2
      exact tail nsd (agree.bind _ _) rest1 rest2

private def bodies (file : File) (type : String) (left right : Value) (scope : List String) :
    (leftSteps rightSteps : List Step) →
      Option { _token : Unit // BodyAgreement file scope type leftSteps rightSteps left right }
  | [], [] => (tags file scope type left right).map fun checked => ⟨(), BodyAgreement.ret checked.property⟩
  | .bind n _ first :: ls, .bind m _ second :: rs => do
    if same : n.text = m.text then
      let value ← calls file scope first second
      let tail ← bodies file type left right (n.text :: scope) ls rs
      some ⟨(), BodyAgreement.bind same value.property tail.property⟩
    else none
  | _, _ => none

private theorem resultTag {file : File} {type : String} {name : Name} {fields : List (Name × Value)}
    {env : Env} {result : Result} {steps : List Step}
    (run : SourceEvaluatesBody file true env steps (.tag name fields) type result) :
    ∃ payload, result = .tag name.text payload := by
  cases run with
  | ret evaluated => cases evaluated; exact ⟨_, rfl⟩
  | bind _ tail => exact resultTag tail
termination_by steps.length

private def ArmSound (file : File) (scope : List String) (type tag : String)
    (arm : MatchArm Value) (steps : List Step) (expected : Value) : Prop :=
  ∀ {env other : Env} {result answer : Result}, NoStoredDefinedOps file → Agree scope env other →
    SourceEvaluatesBody file true env (arm.steps.getD []) arm.result type result →
    SourceEvaluatesBody file true other steps expected type answer →
    ∃ actual fields, result = .tag actual fields ∧ (actual = tag → result = answer)

private theorem arm_sound {file : File} {scope : List String} {type tag : String}
    {arm : MatchArm Value} {steps : List Step} {expected : Value} {name : Name} {fields : List (Name × Value)}
    (written : arm.result = .tag name fields)
    (checked : name.text = tag →
      BodyAgreement file scope type (arm.steps.getD []) steps arm.result expected) :
    ArmSound file scope type tag arm steps expected := by
  intro env other result answer nsd agree first second
  obtain ⟨payload, returned⟩ := resultTag (written ▸ first)
  exact ⟨name.text, payload, returned, fun selected => checked selected nsd agree first second⟩

private def armCheck (file : File) (scope : List String) (type tag : String) (steps : List Step) (expected : Value)
    (arm : MatchArm Value) : Option { _token : Unit // ArmSound file scope type tag arm steps expected } :=
  match h : arm.result with
  | .tag name _ =>
    if selected : name.text = tag then
      (bodies file type arm.result expected scope (arm.steps.getD []) steps).map fun checked =>
        ⟨(), arm_sound h (fun _ => checked.property)⟩
    else some ⟨(), arm_sound h (fun equal => (selected equal).elim)⟩
  | _ => none

private def allArms (file : File) (scope : List String) (type tag : String) (steps : List Step) (expected : Value) :
    (arms : List (MatchArm Value)) →
      Option { _token : Unit // ∀ arm ∈ arms, ArmSound file scope type tag arm steps expected }
  | [] => some ⟨(), by simp⟩
  | head :: tail => do
    let first ← armCheck file scope type tag steps expected head
    let rest ← allArms file scope type tag steps expected tail
    some ⟨(), fun arm member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact first.property
      · exact rest.property arm member⟩

private def RouteSound (file : File) (scope : List String) (type tag : String)
    (actualSteps expectedSteps : List Step) (actual expected : Value) : Prop :=
  ∀ {env other : Env} {result answer : Result}, NoStoredDefinedOps file → Agree scope env other →
    SourceEvaluatesBody file true env actualSteps actual type result →
    SourceEvaluatesBody file true other expectedSteps expected type answer →
    ∃ actualTag fields, result = .tag actualTag fields ∧ (actualTag = tag → result = answer)

private theorem route_sound {file : File} {scope : List String} {type tag : String}
    {subject first alias firstType aliasType next nextType : Name} {pos : Position}
    {pre ignored prepare expected : Value} {arms : List (MatchArm Value)} {tail : List Step}
    (fresh : alias.text ∉ first.text :: scope) (same : first.text = next.text)
    (preparation : CallAgreement file scope pre prepare)
    (checked : ∀ arm ∈ arms, ArmSound file (first.text :: scope) type tag arm tail expected) :
    RouteSound file scope type tag [.bind first firstType pre, .bind alias aliasType ignored]
      (.bind next nextType prepare :: tail) (.matchValue subject [] arms pos) expected := by
  intro env other result answer nsd agree firstRun secondRun
  cases firstRun with
  | bind firstRun remaining =>
    rename_i prepared
    cases secondRun with
    | bind secondRun tailRun =>
      have eq := preparation nsd agree firstRun secondRun
      rw [← same, ← eq] at tailRun
      cases remaining with
      | bind evaluated returned =>
        rename_i selectorValue
        cases returned with
        | ret decision =>
          have agreement := (agree.bind first.text prepared).skip fresh selectorValue
          cases decision with
          | matchLocal _ _ found arm | matchGlobal _ _ _ _ found arm =>
            exact checked _ (List.mem_of_find?_eq_some found) nsd agreement arm tailRun

private def route (file : File) (scope : List String) (type tag : String) :
    (actualSteps expectedSteps : List Step) → (actual expected : Value) →
      Option { _token : Unit // RouteSound file scope type tag actualSteps expectedSteps actual expected }
  | [.bind first _ pre, .bind alias _ _], .bind next _ prepare :: tail, .matchValue _ [] arms _, expected => do
    if ok : alias.text ∉ first.text :: scope ∧ first.text = next.text then
      let preparation ← calls file scope pre prepare
      let checked ← allArms file (first.text :: scope) type tag tail expected arms
      some ⟨(), route_sound ok.1 ok.2 preparation.property checked.property⟩
    else none
  | _, _, _, _ => none

private def paramNames (params : List ParamDecl) : List String :=
  params.map (·.name.text)

private def paramPaths (params : List ParamDecl) : List Path :=
  (paramNames params).map fun name => ⟨name, []⟩

private theorem boundInputs {file : File} {params : List ParamDecl} {args : List Result}
    (shape : ShapeArgs file args params) :
    Agree (paramNames params) (bindParams params args) (bindParams params args) := by
  induction shape with
  | nil => simp [Agree, paramNames]
  | @cons value args p ps _ _ ih => exact ih.bind p.name.text value

private theorem paramReads {file : File} {params : List ParamDecl} {args : List Result}
    (shape : ShapeArgs file args params) (distinct : (paramNames params).Nodup) :
    reads (paramPaths params) (bindParams params args) = some args := by
  induction shape with
  | nil => rfl
  | @cons value args p ps _ remaining ih =>
    have parts := List.nodup_cons.mp distinct
    have agreement := (boundInputs remaining).skip parts.1 value
    have members : ∀ path ∈ paramPaths ps, path.root ∈ paramNames ps := by
      intro path found
      obtain ⟨name, named, rfl⟩ := List.mem_map.mp found
      exact named
    change reads (⟨p.name.text, []⟩ :: paramPaths ps) ((p.name.text, value) :: bindParams ps args) =
      some (value :: args)
    simp [RankedRecordDrain.reads, Path.read, Path.names, Result.project, agreement.reads members, ih parts.2]

private theorem bindParams_agree {left right : List ParamDecl} (names : paramNames left = paramNames right)
    (args : List Result) : bindParams left args = bindParams right args := by
  induction args generalizing left right with
  | nil => cases left <;> cases right <;> rfl
  | cons value rest ih =>
    cases left with
    | nil => cases right <;> simp_all [paramNames, bindParams]
    | cons first more =>
      cases right with
      | nil => simp [paramNames] at names
      | cons second tail =>
        simp only [paramNames, List.map_cons, List.cons.injEq] at names
        simp [bindParams, names.1, ih names.2]

private theorem lookupMissing {params : List ParamDecl} {name : String}
    (absent : name ∉ paramNames params) (args : List Result) :
    (bindParams params args).lookup name = none := by
  induction args generalizing params with
  | nil => cases params <;> rfl
  | cons value rest ih =>
    cases params with
    | nil => rfl
    | cons p ps =>
      simp only [paramNames, List.map_cons, List.mem_cons, not_or] at absent
      simp [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr absent.1, ih absent.2]

private def Sound (file : File) (fn : FnDecl) (claim : Claim) : Prop :=
  ∀ {args result}, NoStoredDefinedOps file → ShapeArgs file args fn.params →
    (conditionValue file (("result", result) :: bindParams fn.params args) claim.holds).isSome = true →
    SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result →
    claim.each = none ∧ expressionTrue file (("result", result) :: bindParams fn.params args) claim = true

private theorem sound {file : File} {fn expected : FnDecl} {claim : Claim}
    {guard root tag helper : Name} {values : List Value}
    (each : claim.each = none)
    (given : claim.given = some (.compare (.path guard []) .eq (.path tag [])))
    (holds : claim.holds = .compare (.path root []) .eq (.call helper values))
    (guardName : guard.text = "result") (rootName : root.text = "result")
    (tagName : tag.text ≠ "result") (tagUnbound : tag.text ∉ paramNames fn.params)
    (resultUnbound : "result" ∉ paramNames fn.params)
    (distinct : (paramNames fn.params).Nodup)
    (named : file.fnNamed? helper.text = some expected)
    (params : paramNames expected.params = paramNames fn.params)
    (type : expected.result.text = fn.result.text)
    (arguments : readArgs file (expected.params.map (·.type.text)) values (paramPaths fn.params) = true)
    (checked : RouteSound file (paramNames fn.params) fn.result.text tag.text fn.steps expected.steps
      fn.returnValue expected.returnValue) :
    Sound file fn claim := by
  intro args result nsd shapes answered run
  let inputs := bindParams fn.params args
  let env := ("result", result) :: inputs
  have members : ∀ path ∈ paramPaths fn.params, path.root ∈ paramNames fn.params := by
    intro path found
    obtain ⟨name, named, rfl⟩ := List.mem_map.mp found
    exact named
  have agreement := boundInputs shapes
  have withResult := agreement.skip resultUnbound result
  have readsInput : reads (paramPaths fn.params) env = some args :=
    (withResult.reads members).trans (paramReads shapes distinct)
  have tagMissing := lookupMissing tagUnbound args
  change (conditionValue file env claim.holds).isSome = true at answered
  rw [holds] at answered
  refine ⟨each, ?_⟩
  change expressionTrue file env claim = true
  cases answer : evalSourceValue file true claimFuel env (.call helper values) "" with
  | none =>
    simp [conditionValue, claimValue, answer, env, rootName, Result.project] at answered
  | some output =>
    obtain ⟨actualArgs, readBack, expectedRun⟩ := observeCall named arguments (withResult.local members).1
      (evalSourceValue_sound file true claimFuel env _ _ _ answer)
    rw [readsInput, Option.some.injEq] at readBack
    subst actualArgs
    rw [bindParams_agree params args, type] at expectedRun
    obtain ⟨actualTag, fields, returned, equal⟩ := checked nsd agreement run expectedRun
    have guardValue : conditionValue file env (.compare (.path guard []) .eq (.path tag [])) =
        some (decide (actualTag = tag.text)) := by
      simp [conditionValue, claimValue, env, inputs, guardName, List.lookup_cons, beq_eq_false_iff_ne.mpr tagName,
        tagMissing, Result.project, returned, ClaimValue.ofResult, compareClaim]
    by_cases selected : actualTag = tag.text
    · have left : claimValue file env (.path root []) = some (.other (.tag actualTag fields)) := by
        simp [claimValue, env, rootName, Result.project, returned, ClaimValue.ofResult]
      have right : claimValue file env (.call helper values) = some (.other (.tag actualTag fields)) := by
        simp only [claimValue, answer, Option.map_some]
        rw [← equal selected, returned]
        rfl
      have holdsValue : conditionValue file env claim.holds = some true := by
        simp [holds, conditionValue, left, right, compareClaim]
      simp [expressionTrue, given, guardValue, selected, holdsValue]
    · simpa [expressionTrue, given, guardValue, selected, holds] using answered

private def certify (file : File) (fn : FnDecl) (claim : Claim) :
    Option { _token : Unit // Sound file fn claim } :=
  match each : claim.each, given : claim.given, holds : claim.holds with
  | none, some (.compare (.path guard []) .eq (.path tag [])),
      .compare (.path root []) .eq (.call helper values) => do
    let expected ← (file.fnNamed? helper.text).attach
    let scope := paramNames fn.params
    if ok : guard.text = "result" ∧ root.text = "result" ∧ tag.text ≠ "result" ∧ tag.text ∉ scope ∧
        "result" ∉ scope ∧ scope.Nodup ∧ paramNames expected.val.params = scope ∧
        expected.val.result.text = fn.result.text ∧
        readArgs file (expected.val.params.map (·.type.text)) values (paramPaths fn.params) = true then
      let checked ← route file scope fn.result.text tag.text fn.steps expected.val.steps
        fn.returnValue expected.val.returnValue
      let ⟨guardName, rootName, tagName, tagUnbound, resultUnbound, distinct, params, type, args⟩ := ok
      some ⟨(), sound each given holds guardName rootName tagName tagUnbound resultUnbound distinct
        expected.property params type args checked.property⟩
    else none
  | _, _, _ => none

private structure Flow where
  locals : List String := []
  aliases : List (Path × Path) := []

private def Flow.origin (flow : Flow) (scope : List String) (path : Path) : Option Path :=
  if scope.contains path.root then some path else flow.aliases.lookup path

private structure Flow.Models (flow : Flow) (scope : List String) (env reference : Env) : Prop where
  inputs : Agree scope env reference
  copies : ∀ path original, flow.aliases.lookup path = some original →
    path.root ∈ flow.locals ∧ (env.lookup path.root).isSome = true ∧ path.read env = original.read reference

private theorem Flow.Models.origin {flow : Flow} {scope : List String} {env reference : Env}
    (models : flow.Models scope env reference) {path original : Path}
    (found : flow.origin scope path = some original) :
    (env.lookup path.root).isSome = true ∧ path.read env = original.read reference := by
  unfold Flow.origin at found
  split at found
  · rename_i inScope
    cases found
    obtain ⟨value, lhs, rhs⟩ := models.inputs path.root (List.contains_iff_mem.mp inScope)
    simp [Path.read, lhs, rhs]
  · exact (models.copies _ _ found).2

private theorem Flow.Models.reads {flow : Flow} {scope : List String} {env reference : Env}
    (models : flow.Models scope env reference) :
    ∀ {paths originals : List Path}, paths.mapM (flow.origin scope) = some originals →
      (∀ path ∈ paths, (env.lookup path.root).isSome = true) ∧ reads paths env = reads originals reference := by
  intro paths
  induction paths with
  | nil =>
    intro originals found
    cases found
    exact ⟨by simp, rfl⟩
  | cons first rest ih =>
    intro originals found
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
    obtain ⟨head, foundHead, tail, foundTail, equal⟩ := found
    cases equal
    obtain ⟨bound, same⟩ := models.origin foundHead
    obtain ⟨tailBound, tailSame⟩ := ih foundTail
    exact ⟨by simpa [List.mem_cons, forall_eq_or_imp] using And.intro bound tailBound,
      by simp [RankedRecordDrain.reads, same, tailSame]⟩

private def copiedFields (file : File) (flow : Flow) (scope : List String)
    (name type : Name) (value : Value) : List (Path × Path) :=
  match value with
  | .parts fields _ => fields.filterMap fun (field, _) => do
    let sourcePath ← ProjectedValue.copiedPath file type.text value [field]
    let original ← flow.origin scope sourcePath
    some (⟨name.text, [field.text]⟩, original)
  | _ => []

private def Flow.bind (file : File) (flow : Flow) (scope : List String) (name type : Name) (value : Value) : Flow :=
  ⟨name.text :: flow.locals, copiedFields file flow scope name type value ++ flow.aliases⟩

private theorem copiedFields_sound {file : File} {flow : Flow} {scope : List String} {env reference : Env}
    {name type : Name} {value : Value} {r : Result} {path original : Path}
    (models : flow.Models scope env reference)
    (member : (path, original) ∈ copiedFields file flow scope name type value)
    (run : SourceEvaluates file true env value type.text r) :
    path.root = name.text ∧ path.read ((name.text, r) :: env) = original.read reference := by
  cases value <;> simp only [copiedFields, List.not_mem_nil] at member
  case parts fields pos =>
    obtain ⟨⟨field, _⟩, _, found⟩ := List.mem_filterMap.mp member
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨sourcePath, located, source, normalized, pathEq, rfl⟩ := found
    subst path
    obtain ⟨bound, same⟩ := models.origin normalized
    have copy := ProjectedValue.copiedPath_sound located bound run
    refine ⟨rfl, ?_⟩
    have read : (Path.mk name.text [field.text]).read ((name.text, r) :: env) = r.project [field] := by
      simp only [Path.read, List.lookup_cons, beq_self_eq_true, Option.bind_some]
      exact projectNames (by rfl)
    exact read.trans (copy.trans same)

private theorem Flow.Models.bind {file : File} {flow : Flow} {scope : List String} {env reference : Env}
    {name type : Name} {value : Value} {r : Result}
    (models : flow.Models scope env reference) (fresh : name.text ∉ scope ++ flow.locals)
    (run : SourceEvaluates file true env value type.text r) :
    (flow.bind file scope name type value).Models scope ((name.text, r) :: env) reference := by
  constructor
  · exact models.inputs.skip (fun present => fresh (List.mem_append_left _ present)) r
  · intro path original found
    change ((copiedFields file flow scope name type value ++ flow.aliases).lookup path) = some original at found
    rw [List.lookup_append] at found
    cases new : (copiedFields file flow scope name type value).lookup path with
    | none =>
      simp [new] at found
      obtain ⟨known, bound, same⟩ := models.copies path original found
      have apart : path.root ≠ name.text := fun eq => fresh (List.mem_append_right _ (eq ▸ known))
      exact ⟨List.mem_cons_of_mem _ known, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using bound,
        by simpa [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using same⟩
    | some alias =>
      simp [new] at found
      subst alias
      obtain ⟨pre, tail, location, _⟩ := List.lookup_eq_some_iff.mp new
      have member : (path, original) ∈ copiedFields file flow scope name type value := by simp [location]
      obtain ⟨root, same⟩ := copiedFields_sound models member run
      exact ⟨by simp [Flow.bind, root], by simp [root], same⟩

private def FieldCallAgreement (file : File) (scope : List String) (flow : Flow) (left right : Value) : Prop :=
  ∀ {env reference : Env} {ty otherTy : String} {a b : Result},
    NoStoredDefinedOps file → flow.Models scope env reference →
    SourceEvaluates file true env left ty a → SourceEvaluates file true reference right otherTy b → a = b

private theorem fieldCalls_sound {file : File} {scope : List String} {flow : Flow}
    {left right : Name} {xs ys : List Value} {fn : FnDecl} {paths originals : List Path}
    (same : left.text = right.text) (named : file.fnNamed? left.text = some fn)
    (normalized : paths.mapM (flow.origin scope) = some originals)
    (roots : rootsIn scope originals = true)
    (lhs : readArgs file (fn.params.map (·.type.text)) xs paths = true)
    (rhs : readArgs file (fn.params.map (·.type.text)) ys originals = true) :
    FieldCallAgreement file scope flow (.call left xs) (.call right ys) := by
  intro env reference ty otherTy a b nsd models runsLeft runsRight
  obtain ⟨leftBound, readEq⟩ := models.reads normalized
  have rightBound := (models.inputs.local (rootsIn_sound roots)).2
  obtain ⟨first, readFirst, runFirst⟩ := observeCall named lhs leftBound runsLeft
  obtain ⟨second, readSecond, runSecond⟩ := observeCall (same ▸ named) rhs rightBound runsRight
  rw [readEq, readSecond, Option.some.injEq] at readFirst
  cases readFirst
  exact body_deterministic nsd runFirst runSecond

private def fieldCalls (file : File) (scope : List String) (flow : Flow) :
    (left right : Value) → Option { _token : Unit // FieldCallAgreement file scope flow left right }
  | .call left xs, .call right ys => do
    let fn ← (file.fnNamed? left.text).attach
    let paths ← xs.mapM pathOf
    let originals ← (paths.mapM (flow.origin scope)).attach
    if ok : left.text = right.text ∧ rootsIn scope originals.val = true ∧
        readArgs file (fn.val.params.map (·.type.text)) xs paths = true ∧
        readArgs file (fn.val.params.map (·.type.text)) ys originals.val = true then
      some ⟨(), fieldCalls_sound ok.1 fn.property originals.property ok.2.1 ok.2.2.1 ok.2.2.2⟩
    else none
  | _, _ => none

private structure FieldGoal where
  selector : List Name
  selected : Name
  field : List Name
  helper : Value

private def FieldSound (file : File) (goal : FieldGoal) (env : Env) (result : Result) : Prop :=
  ∃ tag, result.project goal.selector = some (.tag tag []) ∧
    ∀ answer, tag = goal.selected.text → SourceEvaluates file true env goal.helper "" answer →
      result.project goal.field = some answer

private def FieldLeaf (file : File) (goal : FieldGoal) (scope : List String) (flow : Flow)
    (type : String) (value : Value) : Prop :=
  ∀ {env reference : Env} {result : Result}, NoStoredDefinedOps file → flow.Models scope env reference →
    SourceEvaluates file true env value type result → FieldSound file goal reference result

private theorem fieldLeaf_sound {file : File} {goal : FieldGoal} {scope : List String} {flow : Flow}
    {type : String} {value : Value} {selector : ProjectedValue.Site} {tag : Name} {choice : ChoiceDecl}
    (located : ProjectedValue.site file goal.selector type value = some selector)
    (direct : selector.remaining = []) (written : selector.value = .path tag [])
    (declared : choiceOf? file selector.type tag.text = some choice)
    (checked : tag.text = goal.selected.text →
      ∃ target, ProjectedValue.site file goal.field type value = some target ∧ target.remaining = [] ∧
        FieldCallAgreement file scope flow target.value goal.helper) :
    FieldLeaf file goal scope flow type value := by
  intro env reference result nsd models run
  obtain ⟨actual, evaluated, projected⟩ := ProjectedValue.site_sound located run
  rw [written] at evaluated
  have same := evaluates_deterministic nsd evaluated (.tagAlone declared)
  refine ⟨tag.text, by simpa [direct, Result.project, same] using projected, ?_⟩
  intro answer selected expected
  obtain ⟨target, found, direct, agreement⟩ := checked selected
  obtain ⟨actual, ran, field⟩ := ProjectedValue.site_sound found run
  simpa [direct, Result.project, agreement nsd models ran expected] using field

private def fieldLeaf (file : File) (goal : FieldGoal) (scope : List String) (flow : Flow)
    (type : String) (value : Value) : Option { _token : Unit // FieldLeaf file goal scope flow type value } := do
  let selector ← (ProjectedValue.site file goal.selector type value).attach
  if direct : selector.val.remaining = [] then
    match shape : selector.val.value with
    | .path tag [] =>
      let declared ← (choiceOf? file selector.val.type tag.text).attach
      if chosen : tag.text = goal.selected.text then
        let target ← (ProjectedValue.site file goal.field type value).attach
        if exposed : target.val.remaining = [] then
          let agrees ← fieldCalls file scope flow target.val.value goal.helper
          some ⟨(), fieldLeaf_sound selector.property direct shape declared.property
            (fun _ => ⟨target.val, target.property, exposed, agrees.property⟩)⟩
        else none
      else some ⟨(), fieldLeaf_sound selector.property direct shape declared.property (fun h => (chosen h).elim)⟩
    | _ => none
  else none

private def fieldFlow (file : File) (goal : FieldGoal) (scope : List String) :
    Nat → Flow → String → List Step → Value → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, flow, type, .bind name ty value :: rest, result =>
    !(scope ++ flow.locals).contains name.text &&
      fieldFlow file goal scope fuel (flow.bind file scope name ty value) type rest result
  | _ + 1, _, _, _ :: _, _ => false
  | fuel + 1, flow, type, [], result =>
    match result with
    | .ifValue _ _ _ _ yes no _ =>
      fieldFlow file goal scope fuel flow type (yes.steps.getD []) yes.result &&
        fieldFlow file goal scope fuel flow type (no.steps.getD []) no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm => fieldFlow file goal scope fuel flow type (arm.steps.getD []) arm.result
    | _ => (fieldLeaf file goal scope flow type result).isSome

private theorem fieldFlow_sound {file : File} {goal : FieldGoal} {scope : List String}
    {fuel : Nat} {flow : Flow} {type : String} {steps : List Step} {value : Value}
    {env reference : Env} {result : Result}
    (nsd : NoStoredDefinedOps file) (models : flow.Models scope env reference)
    (checked : fieldFlow file goal scope fuel flow type steps value = true)
    (run : SourceEvaluatesBody file true env steps value type result) : FieldSound file goal reference result := by
  induction fuel generalizing flow type steps value env result with
  | zero => simp [fieldFlow] at checked
  | succ fuel ih =>
    cases run with
    | bind evaluated rest =>
      simp only [fieldFlow, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at checked
      exact ih (models.bind checked.1 evaluated) checked.2 rest
    | ret evaluated =>
      simp only [fieldFlow] at checked
      split at checked
      · simp only [Bool.and_eq_true] at checked
        cases evaluated with
        | ifValue _ _ _ branch =>
          split at branch
          · exact ih models checked.1 branch
          · exact ih models checked.2 branch
      · simp only [List.all_eq_true] at checked
        cases evaluated with
        | matchLocal _ _ found arm | matchGlobal _ _ _ _ found arm =>
          exact ih models (checked _ (List.mem_of_find?_eq_some found)) arm
      · obtain ⟨proof, _⟩ := Option.isSome_iff_exists.mp checked
        exact proof.property nsd models evaluated

private theorem projected_sound {file : File} {fn : FnDecl} {claim : Claim} {goal : FieldGoal}
    {left resultName helper : Name} {arguments : List Value}
    (helperShape : goal.helper = .call helper arguments)
    (each : claim.each = none)
    (given : claim.given = some (.compare (.path resultName goal.selector) .eq (.path goal.selected [])))
    (holds : claim.holds = .compare (.path left goal.field) .eq goal.helper)
    (resultRoot : resultName.text = "result") (leftRoot : left.text = "result")
    (tagName : goal.selected.text ≠ "result") (tagUnbound : goal.selected.text ∉ paramNames fn.params)
    (resultUnbound : "result" ∉ paramNames fn.params)
    (checked : fieldFlow file goal (paramNames fn.params) 64 {} fn.result.text fn.steps fn.returnValue = true) :
    Sound file fn claim := by
  intro args result nsd shapes answered run
  let inputs := bindParams fn.params args
  let reference := ("result", result) :: inputs
  have sameInputs : Agree (paramNames fn.params) inputs reference := by
    intro root member
    obtain ⟨value, right, left⟩ := (boundInputs shapes).skip resultUnbound result root member
    exact ⟨value, left, right⟩
  have models : ({} : Flow).Models (paramNames fn.params) inputs reference :=
    ⟨sameInputs, by simp⟩
  obtain ⟨tag, selection, proven⟩ := fieldFlow_sound nsd models checked run
  have guard : conditionValue file reference (.compare (.path resultName goal.selector) .eq (.path goal.selected [])) =
      some (decide (tag = goal.selected.text)) := by
    simp [conditionValue, claimValue, reference, inputs, resultRoot, List.lookup_cons,
      beq_eq_false_iff_ne.mpr tagName, lookupMissing tagUnbound args, selection, ClaimValue.ofResult, compareClaim]
  change (conditionValue file reference claim.holds).isSome = true at answered
  refine ⟨each, ?_⟩
  change expressionTrue file reference claim = true
  by_cases selected : tag = goal.selected.text
  · rw [holds, helperShape] at answered
    cases computed : evalSourceValue file true claimFuel reference (.call helper arguments) "" with
    | none =>
      cases found : claimValue file reference (.path left goal.field) <;>
        simp [conditionValue, claimValue, computed] at answered
    | some answer =>
      have projected := proven answer selected
        (helperShape.symm ▸ evalSourceValue_sound file true claimFuel reference _ _ _ computed)
      have lhs : claimValue file reference (.path left goal.field) = some (ClaimValue.ofResult answer) := by
        simp [claimValue, reference, leftRoot, projected]
      have rhs : claimValue file reference goal.helper = some (ClaimValue.ofResult answer) := by
        simp [helperShape, claimValue, computed]
      have exactAnswer : conditionValue file reference claim.holds = some true := by
        rw [holds]
        cases answer <;> simp [conditionValue, lhs, rhs, ClaimValue.ofResult, compareClaim]
      simp [expressionTrue, given, guard, selected, exactAnswer]
  · simpa [expressionTrue, given, guard, selected] using answered

private def certifyField (file : File) (fn : FnDecl) (claim : Claim) :
    Option { _token : Unit // Sound file fn claim } :=
  match each : claim.each, given : claim.given, holds : claim.holds with
  | none, some (.compare (.path result (selector :: selectors)) .eq (.path selected [])),
      .compare (.path left field) .eq (.call helper args) =>
    let goal : FieldGoal := ⟨selector :: selectors, selected, field, .call helper args⟩
    let scope := paramNames fn.params
    if ok : result.text = "result" ∧ left.text = "result" ∧ selected.text ≠ "result" ∧
        selected.text ∉ scope ∧ "result" ∉ scope ∧
        fieldFlow file goal scope 64 {} fn.result.text fn.steps fn.returnValue = true then
      let ⟨root, leftRoot, tag, absent, resultAbsent, checked⟩ := ok
      some ⟨(), projected_sound (goal := goal) rfl each given holds root leftRoot tag absent resultAbsent checked⟩
    else none
  | _, _, _ => none

def proves (file : File) (fn : FnDecl) (claim : Claim) : Bool :=
  ((certify file fn claim).orElse fun _ => certifyField file fn claim).isSome

theorem proves_sound {file : File} {fn : FnDecl} {claim : Claim} {args : List Result} {result : Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : proves file fn claim = true)
    (answered : (conditionValue file (("result", result) :: bindParams fn.params args) claim.holds).isSome = true)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    claim.each = none ∧ expressionTrue file (("result", result) :: bindParams fn.params args) claim = true := by
  obtain ⟨certificate, _⟩ := Option.isSome_iff_exists.mp checked
  exact certificate.property nsd shapes answered run

end Buttermilk.Verification.GuardedReturnReplay
