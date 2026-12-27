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

def proves (file : File) (fn : FnDecl) (claim : Claim) : Bool :=
  (certify file fn claim).isSome

theorem proves_sound {file : File} {fn : FnDecl} {claim : Claim} {args : List Result} {result : Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args fn.params)
    (checked : proves file fn claim = true)
    (answered : (conditionValue file (("result", result) :: bindParams fn.params args) claim.holds).isSome = true)
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    claim.each = none ∧ expressionTrue file (("result", result) :: bindParams fn.params args) claim = true := by
  obtain ⟨certificate, _⟩ := Option.isSome_iff_exists.mp checked
  exact certificate.property nsd shapes answered run

end Buttermilk.Verification.GuardedReturnReplay
