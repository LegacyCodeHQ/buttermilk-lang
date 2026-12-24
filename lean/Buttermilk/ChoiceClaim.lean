import Buttermilk.EveryItem

/-!
# A guarantee about the choice returned

`ensures result != onTrack when launch.day < expected` (notebook: reference/verification,
A guarantee about the choice returned). Every path returns a choice the guarantee allows, but
those whose branches rule the condition out. A path has one by writing it, by calling a function
that guarantees as much, by a local or a fold that has one, or by a branch that shows a value is
not the choice ruled out.
-/

namespace Buttermilk.Verification

/-- A name that is no parameter is not bound. -/
theorem absentInput (name : String) : ∀ (params : List ParamDecl) (args : List Result),
    (params.any (·.name.text == name)) = false → (bindParams params args).lookup name = none
  | [], _, _ => by simp [bindParams]
  | _ :: _, [], _ => by simp [bindParams]
  | p :: ps, _ :: args, absent => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at absent
    have different : (name == p.name.text) = false := by simpa [BEq.comm] using absent.1
    simpa [bindParams, List.lookup_cons, different] using absentInput name ps args absent.2

/-- A value of a type with choices is one. -/
theorem resultChoice {file : File} {ty tag : String} {r : Result}
    (declared : (choiceOf? file ty tag).isSome = true) (shape : HasShape file r ty) :
    ∃ name fields, r = .tag name fields := by
  unfold choiceOf? at declared
  split at declared <;> try contradiction
  cases shape <;> try solve | exact ⟨_, _, rfl⟩
  all_goals simp_all [File.rangeItem?]

namespace ChoiceClaim

open EachCondition (Operand Cond Names Ways sideOf sideOf_result condOf condOf_sound branchWays armFact branchWays_sound armFact_sound
  keyOf signsOf)
open RelationalReturns (Context BindingModels bodyDepth)

/-- What a guarantee says of the choice returned. A choice is named
alone, whatever its parts hold. -/
inductive Test where
  | is (tag : String)
  | isnt (tag : String)
  | both (left right : Test)
  | either (left right : Test)

/-- The choice a value is, whatever its parts hold. -/
def chosen : Result → Option String
  | .tag name _ => some name
  | _ => none

def Test.eval (choice : Option String) : Test → Bool
  | .is tag => choice == some tag
  | .isnt tag => choice != some tag
  | .both a b => a.eval choice && b.eval choice
  | .either a b => a.eval choice || b.eval choice

private def Test.tags : Test → List String
  | .is tag | .isnt tag => [tag]
  | .both a b | .either a b => a.tags ++ b.tags

/-- A choice a test does not name is to it as no choice. -/
private theorem Test.eval_other {name : String} : ∀ {t : Test}, name ∉ t.tags → t.eval (some name) = t.eval none
  | .is tag, free | .isnt tag, free => by
    have other : name ≠ tag := by simpa [Test.tags] using free
    simp [Test.eval, other, bne]
  | .both a b, free | .either a b, free => by
    simp only [Test.tags, List.mem_append, not_or] at free
    simp [Test.eval, Test.eval_other free.1, Test.eval_other free.2]

/-- Whether every choice the first test allows is one the second does. -/
private def Test.implies (inner outer : Test) : Bool :=
  (none :: (inner.tags ++ outer.tags).map some).all fun choice => !inner.eval choice || outer.eval choice

private theorem Test.implies_sound {inner outer : Test} (ruled : inner.implies outer = true) {choice : Option String}
    (holds : inner.eval choice = true) : outer.eval choice = true := by
  have each := List.all_eq_true.mp ruled
  cases choice with
  | none => simpa [holds] using each none (by simp)
  | some name =>
    by_cases named : name ∈ inner.tags ++ outer.tags
    · simpa [holds] using each (some name) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨name, named, rfl⟩))
    · simp only [List.mem_append, not_or] at named
      rw [Test.eval_other named.1] at holds
      rw [Test.eval_other named.2]
      simpa [holds] using each none (by simp)

/-- A comparison that holds of a value the test refuses, where one can be written. -/
private def Test.refusal (operand : Operand) : Test → Cond
  | .is _ => .always
  | .isnt tag => .atom ⟨operand, signsOf .eq, .is (.tag tag)⟩
  | .both a b => .either (a.refusal operand) (b.refusal operand)
  | .either a b => .both (a.refusal operand) (b.refusal operand)

private theorem Test.refusal_sound {file : File} {inputs : Env} {v r : Result} {operand : Operand}
    (known : operand.key file inputs v = keyOf r) :
    ∀ {t : Test}, t.eval (chosen r) = false → (t.refusal operand).value file inputs v = true
  | .is _, _ => rfl
  | .isnt tag, refused => by
    simp only [Test.eval, bne_eq_false_iff_eq] at refused
    have key : keyOf r = some (.tag tag) := by
      unfold chosen at refused
      split at refused <;> simp at refused
      subst refused
      rfl
    simp [Test.refusal, Cond.value, EachCondition.Atom.value, known, key, Operand.key_is, signsOf, EachCondition.Signs.test]
  | .both a b, refused => by
    simp only [Test.eval, Bool.and_eq_false_iff] at refused
    rcases refused with refused | refused <;> simp [Test.refusal, Cond.value, Test.refusal_sound known refused]
  | .either a b, refused => by
    simp only [Test.eval, Bool.or_eq_false_iff] at refused
    simp [Test.refusal, Cond.value, Test.refusal_sound known refused.1, Test.refusal_sound known refused.2]

structure Goal where
  test : Test
  /-- When it is owed. -/
  given : Cond

private def testOf (file : File) (f : FnDecl) : Condition → Option Test
  | .compare (.path subject []) comparison (.path tag []) =>
    if subject.text == "result" && tag.text != "result" && !f.params.any (·.name.text == tag.text) &&
        (choiceOf? file f.result.text tag.text).isSome then
      match comparison with
      | .eq => some (.is tag.text)
      | .ne => some (.isnt tag.text)
      | _ => none
    else none
  | .both a b =>
    match testOf file f a, testOf file f b with
    | some a, some b => some (.both a b)
    | _, _ => none
  | .either a b =>
    match testOf file f a, testOf file f b with
    | some a, some b => some (.either a b)
    | _, _ => none
  | _ => none

/-- What a guarantee about no list says of the choice returned, and when. -/
def goalFor (file : File) (f : FnDecl) (c : Claim) : Option Goal :=
  match c.each, testOf file f c.holds, EveryItem.givenFor file f "result" f.result.text c.given with
  | none, some test, some cond => if cond.itemless then some ⟨test, cond⟩ else none
  | _, _, _ => none

/-- Tests a binding's value is known to pass on the current path. -/
private abbrev TagFacts := List (String × Test)
private abbrev BindingTests := Context → Names → Ways → Value → List Test

private def noBindingTests : BindingTests := fun _ _ _ _ => []

private def TagFacts.excludes (tags : TagFacts) (name tag : String) : Bool :=
  tags.any fun (localName, test) => localName == name && !test.eval (some tag)

/-- Whether what the steps return is a choice the test allows, where the condition holds. `kept`
holds the names of values that are. -/
private def allows (file : File) (claims : Relations.ClaimCheck) (facts : BindingFacts) (goal : Goal) (bindingTests : BindingTests) :
    Nat → Context → Names → List String → TagFacts → Ways → String → List Step → Value → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel + 1, ctx, names, kept, tags, known, type, .bind n t v :: rest, ret =>
    allows file claims facts goal bindingTests fuel (ctx.bind file facts n t v) (names.bind file n.text t.text v)
      ((if allows file claims facts goal bindingTests fuel ctx names kept tags known t.text [] v then [n.text] else []) ++ kept.filter (· != n.text))
      ((bindingTests ctx names known v).map (n.text, ·) ++ tags.filter (·.1 != n.text))
      known type rest ret
  | fuel + 1, ctx, names, kept, tags, known, type, [], ret =>
    known.refute goal.given ||
    (sideOf file names type ret).any (fun operand => known.refute (goal.test.refusal operand)) ||
    match ret with
    | .tag tag _ => goal.test.eval (some tag.text)
    | .path name [] => if (choiceOf? file type name.text).isSome then goal.test.eval (some name.text) else kept.contains name.text
    | .ifValue op left right operandType yes no _ =>
      allows file claims facts goal bindingTests fuel (ctx.refine file operandType op.op true left right) names kept tags
          ((branchWays file names 64 op.op operandType left right true).both known) type (yes.steps.getD []) yes.result &&
        allows file claims facts goal bindingTests fuel (ctx.refine file operandType op.op false left right) names kept tags
          ((branchWays file names 64 op.op operandType left right false).both known) type (no.steps.getD []) no.result
    | .matchValue subject [] arms _ =>
      arms.all fun arm => tags.excludes subject.text arm.tag.text || allows file claims facts goal bindingTests fuel ctx names kept tags
        (Ways.both [armFact names subject.text arm.tag.text] known) type (arm.steps.getD []) arm.result
    | .forValue item _ collectionType acc initial body _ =>
      allows file claims facts goal bindingTests fuel ctx names kept tags known type [] initial &&
        allows file claims facts goal bindingTests fuel
          ((ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown acc.text type)
          ((names.filter (·.1 != item.text)).filter (·.1 != acc.text))
          (acc.text :: (kept.filter (· != item.text)).filter (· != acc.text))
          ((tags.filter (·.1 != item.text)).filter (·.1 != acc.text)) known type (body.steps.getD []) body.result
    | value =>
      match Relations.callParts value with
      | none => false
      | some (key, args) =>
        match file.fnNamed? key with
        | none => false
        | some g =>
          Relations.callReady file claims ctx.scope ctx.records ctx.assumptions key args g &&
            g.claims.any fun c => (goalFor file g c).any fun inner => claims g c && inner.test.implies goal.test &&
              goal.given.within inner.given known file names g.params (Relations.callTypes g value) args
  | _, _, _, _, _, _, _, _, _ => false

private def inputNames (f : FnDecl) : Names := f.params.map fun p => (p.name.text, .input p.name.text [])

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    allows file claims (Relations.bindingFacts file claims) goal noBindingTests (bodyDepth f.steps f.returnValue)
      (RelationalReturns.inputs file f) (inputNames f) [] [] [[]] f.result.text f.steps f.returnValue

/-- What a called function guarantees of the choice it returns holds of what a call to it returns.
The condition reads the arguments alone, so what stands for the result in it does not matter. -/
def CalleeChoices (file : File) (claims : Relations.ClaimCheck) : Prop :=
  ∀ {scope records assumptions key args g env types rs r c goal},
    GuardModels (records : RecordScope).guards env → file.fnNamed? key = some g →
    Relations.callReady file claims scope records assumptions key args g = true →
    SourceEvaluatesArgs file true env args types rs →
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
    c ∈ g.claims → claims g c = true → goalFor file g c = some goal →
    ∀ v, goal.given.value file (bindParams g.params rs) v = true → goal.test.eval (chosen r) = true

private def Kept (test : Test) (env : Env) (kept : List String) : Prop :=
  ∀ name ∈ kept, ∃ q, env.lookup name = some q ∧ test.eval (chosen q) = true

private theorem Kept.bind {test : Test} {env : Env} {kept : List String} {name : String} {q : Result} (has : Kept test env kept) :
    Kept test ((name, q) :: env) (kept.filter (· != name)) := by
  intro other member
  obtain ⟨member, apart⟩ := List.mem_filter.mp member
  obtain ⟨p, seen, met⟩ := has other member
  exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp apart)] using seen, met⟩

private theorem Names.Hold.drop {names : Names} {file : File} {inputs env : Env} {v q : Result} {name : String}
    (held : names.Hold file inputs env v) : EachCondition.Names.Hold (names.filter (·.1 != name)) file inputs ((name, q) :: env) v := by
  refine ⟨held.1, fun other operand member => ?_⟩
  obtain ⟨member, apart⟩ := List.mem_filter.mp member
  obtain ⟨p, seen, result⟩ := held.2 other operand member
  exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp apart)] using seen, result⟩

private def TagFacts.Hold (tags : TagFacts) (env : Env) : Prop :=
  ∀ name test, (name, test) ∈ tags → ∃ q, env.lookup name = some q ∧ test.eval (chosen q) = true

private theorem TagFacts.Hold.drop {tags : TagFacts} {env : Env} {name : String} {q : Result}
    (held : tags.Hold env) : TagFacts.Hold (tags.filter (·.1 != name)) ((name, q) :: env) := by
  intro other test member
  obtain ⟨inTags, apart⟩ := List.mem_filter.mp member
  obtain ⟨v, seen, holds⟩ := held other test inTags
  exact ⟨v, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp apart)] using seen, holds⟩

private theorem TagFacts.Hold.permits {tags : TagFacts} {env : Env} {name tag : String}
    {fields : List (String × Result)} (held : tags.Hold env) (seen : env.lookup name = some (.tag tag fields)) :
    tags.excludes name tag = false := by
  cases excludes : tags.excludes name tag with
  | false => rfl
  | true =>
    obtain ⟨⟨other, test⟩, member, blocked⟩ := List.any_eq_true.mp excludes
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at blocked
    obtain ⟨v, read, holds⟩ := held other test member
    rw [blocked.1, seen] at read
    cases read
    simp [chosen, blocked.2] at holds

private theorem TagFacts.Hold.unbound {tags : TagFacts} {env : Env} {name tag : String}
    (held : tags.Hold env) (missing : env.lookup name = none) :
    tags.excludes name tag = false := by
  cases excludes : tags.excludes name tag with
  | false => rfl
  | true =>
    obtain ⟨⟨other, test⟩, member, blocked⟩ := List.any_eq_true.mp excludes
    simp only [Bool.and_eq_true, beq_iff_eq] at blocked
    obtain ⟨v, read, _⟩ := held other test member
    rw [blocked.1, missing] at read
    contradiction

private def BindingTests.Sound (tests : BindingTests) (file : File) (inputs : Env) (v : Result) : Prop :=
  ∀ {ctx env names known value type q}, ctx.Models env → names.Hold file inputs env v →
    known.Hold file inputs v → SourceEvaluates file true env value type q →
      ∀ test ∈ tests ctx names known value, test.eval (chosen q) = true

private theorem noBindingTests_sound {file : File} {inputs : Env} {v : Result} :
    noBindingTests.Sound file inputs v := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ member
  cases member

private theorem allows_sound {file : File} {claims : Relations.ClaimCheck} {facts : BindingFacts}
    (helpers : BindingModels file facts) (callees : CalleeChoices file claims) {goal : Goal} {inputs : Env} {v : Result}
    (owed : goal.given.value file inputs v = true) {tests : BindingTests} (sound : tests.Sound file inputs v) :
    ∀ fuel {ctx : Context} {env : Env} {names : Names} {kept : List String} {tags : TagFacts} {known : Ways}
      {type : String} {steps : List Step} {ret : Value} {r : Result},
      ctx.Models env → names.Hold file inputs env v → Kept goal.test env kept → tags.Hold env → known.Hold file inputs v →
      allows file claims facts goal tests fuel ctx names kept tags known type steps ret = true →
      SourceEvaluatesBody file true env steps ret type r → goal.test.eval (chosen r) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [allows] at ok
  | fuel + 1, ctx, env, names, kept, tags, known, type, steps, ret, r, models, held, has, live, said, ok, run => by
    have again := @allows_sound file claims facts helpers callees goal inputs v owed tests sound fuel
    cases steps with
    | cons step rest =>
      cases step <;> simp only [allows] at ok <;> try contradiction
      rename_i n t value
      cases run with
      | bind evaluated body =>
        rename_i a
        refine again (models.bind helpers evaluated) (held.bind evaluated) ?_ ?_ said ok body
        · intro name member
          rcases List.mem_append.mp member with added | old
          · split at added
            · rename_i proved
              cases List.mem_singleton.mp added
              exact ⟨a, by simp, again models held has live said proved (.ret evaluated)⟩
            · cases added
          · exact has.bind name old
        · intro name test member
          rcases List.mem_append.mp member with fresh | old
          · obtain ⟨granted, listed, equal⟩ := List.mem_map.mp fresh
            cases equal
            exact ⟨a, by simp, sound models held said evaluated _ listed⟩
          · exact live.drop name test old
    | nil =>
      cases run with
      | ret ev =>
      simp only [allows, Bool.or_eq_true] at ok
      rcases ok with (ruled | ruled) | ok
      · rw [Ways.refute_sound ruled said] at owed
        contradiction
      · obtain ⟨operand, side, ruled⟩ := (Option.any_eq_true ..).mp ruled
        have key : operand.key file inputs v = keyOf r := by
          rcases sideOf_result held side ev with ⟨key, rfl, fits⟩ | result
          · simp [Operand.key_is, fits]
          · exact EachCondition.result_key result
        cases refused : goal.test.eval (chosen r) with
        | true => rfl
        | false =>
          have holds := Test.refusal_sound (inputs := inputs) (v := v) key refused
          rw [Ways.refute_sound ruled said] at holds
          contradiction
      · split at ok
        · cases ev with
          | tag _ => simpa [chosen] using ok
        · split at ok
          · rename_i isTag
            cases ev with
            | tagAlone _ => simpa [chosen] using ok
            | param free _ _ _ => simp [free rfl] at isTag
            | value free _ _ _ _ _ => simp [free rfl] at isTag
          · rename_i untagged
            simp only [List.contains_eq_mem, decide_eq_true_eq] at ok
            obtain ⟨q, seen, met⟩ := has _ ok
            cases ev with
            | tagAlone isTag => simp [isTag] at untagged
            | param _ actual projected _ =>
              rw [seen] at actual
              cases actual
              simp only [Result.project, Option.some.injEq] at projected
              exact projected ▸ met
            | value _ missing _ _ _ _ => rw [seen] at missing; contradiction
        · simp only [Bool.and_eq_true] at ok
          cases ev with
          | ifValue _ first second body =>
            dsimp only at body
            split at body
            · rename_i taken
              exact again (models.refine first second taken) held has live ((branchWays_sound held _ first second taken).both said) ok.1 body
            · rename_i skipped
              have skipped := Bool.eq_false_iff.mpr skipped
              exact again (models.refine first second skipped) held has live
                ((branchWays_sound held _ first second skipped).both said) ok.2 body
        · cases ev with
          | matchLocal _ subject found branch =>
            have tag := List.find?_some found
            simp only [beq_iff_eq] at tag
            exact again models held has live (Ways.Hold.both ⟨_, List.mem_singleton_self _, armFact_sound held (tag ▸ subject)⟩ said)
              (by simpa [live.permits (tag ▸ subject)] using
                List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
          | matchGlobal _ missing _ _ found branch =>
            exact again models held has live
              (Ways.Hold.both ⟨_, List.mem_singleton_self _, EachCondition.armFact_unread held missing⟩ said)
              (by simpa [live.unbound missing] using
                List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
        · simp only [Bool.and_eq_true] at ok
          cases ev with
          | forValue _ _ _ first fold =>
            refine fold.keeps (holds := fun q => goal.test.eval (chosen q) = true) (fun {value state next} met turn => ?_)
              (again models held has live said ok.1 (.ret first))
            refine again models.bindUnknown.bindUnknown (Names.Hold.drop (Names.Hold.drop held)) ?_ live.drop.drop said ok.2 turn
            intro name member
            rcases List.mem_cons.mp member with rfl | old
            · exact ⟨state, by simp, met⟩
            · exact has.bind.bind name old
        · split at ok <;> try contradiction
          rename_i key args call
          split at ok <;> try contradiction
          rename_i g found
          simp only [Bool.and_eq_true, List.any_eq_true] at ok
          obtain ⟨ready, c, member, ok⟩ := ok
          obtain ⟨inner, isGoal, ok⟩ := (Option.any_eq_true ..).mp ok
          simp only [Bool.and_eq_true] at ok
          obtain ⟨⟨checked, implied⟩, within⟩ := ok
          obtain ⟨rs, evaluated, body⟩ := Relations.call_runs call found ev
          exact Test.implies_sound implied (callees models.guards found ready evaluated body member checked isGoal v
            (EachCondition.Cond.within_sound held evaluated said within owed))

private theorem testOf_sound_at {file : File} {f : FnDecl} {env : Env} {r : Result}
    (shape : HasShape file r f.result.text) (result : env.lookup "result" = some r)
    (absent : ∀ tag, tag ≠ "result" → f.params.any (·.name.text == tag) = false → env.lookup tag = none) :
    ∀ {c : Condition} {t : Test}, testOf file f c = some t →
      conditionValue file env c = some (t.eval (chosen r)) := by
  intro c
  induction c with
  | compare left comparison right =>
    intro t known
    unfold testOf at known
    split at known <;> try contradiction
    · rename_i subject comparison tag same
      cases same
      split at known <;> try contradiction
      rename_i eligible
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at eligible
      obtain ⟨⟨⟨isResult, notResult⟩, notParam⟩, choice⟩ := eligible
      have missing := absent tag.text notResult notParam
      obtain ⟨name, fields, rfl⟩ := resultChoice choice shape
      cases comparison <;> simp at known <;> subst known <;>
        simp [conditionValue, claimValue, isResult, result, missing, Result.project,
          ClaimValue.ofResult, compareClaim, Test.eval, chosen, Bool.beq_eq_decide_eq, bne]
    all_goals rename_i same; cases same
  | both a b left right | either a b left right =>
    intro t known
    simp only [testOf] at known
    split at known <;> try contradiction
    rename_i first second
    cases known
    simp [conditionValue, left first, right second, Test.eval]

private theorem inputNames_hold {file : File} {f : FnDecl} {args : List Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params) (v : Result) :
    (inputNames f).Hold file (bindParams f.params args) (bindParams f.params args) v := by
  refine ⟨nsd, fun name operand member => ?_⟩
  obtain ⟨param, declared, eq⟩ := List.mem_map.mp member
  cases eq
  obtain ⟨found, is⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := (·.name.text == param.name.text)) |>.mpr ⟨param, declared, beq_self_eq_true _⟩)
  obtain ⟨q, seen, _⟩ := shapedParameter shapes is
  exact ⟨q, seen, by simp [Operand.result, EachCondition.named, Result.project, seen]⟩

/-- A proved guarantee about the choice returned holds. -/
theorem proves_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim} {args : List Result}
    {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (answers : ∀ condition, c.given = some condition →
      EachCondition.ConditionAnswers file (("result", r) :: bindParams f.params args) condition)
    (helpers : BindingModels file (Relations.bindingFacts file claims)) (callees : CalleeChoices file claims)
    (checked : proves file claims f c = true) (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    c.each = none ∧ expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  obtain ⟨goal, isGoal, checked⟩ := (Option.any_eq_true ..).mp checked
  unfold goalFor at isGoal
  split at isGoal <;> try contradiction
  rename_i test cond single tested conditions
  split at isGoal <;> try contradiction
  cases isGoal
  refine ⟨single, ?_⟩
  have names := inputNames_hold nsd shapes r
  have answer := testOf_sound_at shape
    (env := ("result", r) :: bindParams f.params args) (by simp)
    (fun tag distinct notParam => by
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr distinct, absentInput _ _ _ notParam]) tested
  have proved := fun owed => allows_sound (goal := ⟨test, cond⟩) helpers callees owed noBindingTests_sound _ models names (by simp [Kept]) (by simp [TagFacts.Hold])
    ⟨[], by simp, by simp⟩ checked run
  cases when : c.given with
  | none =>
    rw [when] at conditions
    have always : cond = .always := by simpa [EveryItem.givenFor] using conditions.symm
    simp [expressionTrue, when, answer, proved (by simp [always, Cond.value])]
  | some condition =>
    rw [when] at conditions
    have value := condOf_sound (.whole f args r) listOK nsd shapes shape (answers _ when) conditions
    cases met : cond.value file (bindParams f.params args) r with
    | false => simp [expressionTrue, when, value, met, answer]
    | true => simp [expressionTrue, when, value, met, answer, proved met]

/-- A quantified choice guarantee over an input list. -/
structure EachGoal where
  binder : Name
  root : Name
  parts : List Name
  element : String
  goal : Goal

private def eachGoalFor (file : File) (f : FnDecl) (c : Claim) : Option EachGoal :=
  match c.each with
  | some ⟨binder, .path root parts⟩ => do
    let element ← EveryItem.itemType file f root parts
    -- The bound item and result have separate meanings from every choice name in the claim.
    let withItem := { f with params := ⟨binder, ⟨element, binder.position⟩⟩ :: f.params }
    let test ← testOf file withItem c.holds
    let given ← EveryItem.givenFor file f binder.text element c.given
    if root.text != "result" && binder.text != "result" then
      some ⟨binder, root, parts, element, ⟨test, given⟩⟩
    else none
  | _ => none

/-- A checked choice guarantee can be used for an item of the list received by its callee. -/
def CalleeEachChoices (file : File) (claims : Relations.ClaimCheck) : Prop :=
  ∀ {scope records assumptions key args g env types rs r c q},
    GuardModels (records : RecordScope).guards env → file.fnNamed? key = some g →
    Relations.callReady file claims scope records assumptions key args g = true →
    SourceEvaluatesArgs file true env args types rs →
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
    c ∈ g.claims → claims g c = true → eachGoalFor file g c = some q →
    ∃ items, ((bindParams g.params rs).lookup q.root.text).bind (·.project q.parts) = some (.list items) ∧
      ∀ v ∈ items, q.goal.given.value file (bindParams g.params rs) v = true → q.goal.test.eval (chosen r) = true

private def EachGoal.listOperand (q : EachGoal) : Operand :=
  .input q.root.text (q.parts.map Name.text)

private theorem EachGoal.listGives {file : File} {q : EachGoal} {env : Env} {v : Result} {items : List Result} :
    q.listOperand.Gives file env v (.list items) ↔
      (env.lookup q.root.text).bind (·.project q.parts) = some (.list items) := by
  change ((env.lookup q.root.text).bind (·.project (EachCondition.named (q.parts.map Name.text))) =
    some (.list items)) ↔ _
  cases env.lookup q.root.text with
  | none => rfl
  | some value =>
    simp only [Option.bind_some]
    rw [projectNames (b := q.parts) (by simp [EachCondition.named, List.map_map, Function.comp_def])]

private def eachBindingTests (file : File) (claims : Relations.ClaimCheck) (q : EachGoal) : BindingTests :=
  fun ctx names known value =>
    match Relations.callParts value with
    | some (key, args) =>
      match file.fnNamed? key with
      | some g =>
        if Relations.callReady file claims ctx.scope ctx.records ctx.assumptions key args g then
          let types := Relations.callTypes g value
          g.claims.filterMap fun c => do
            let inner ← eachGoalFor file g c
            if claims g c &&
                EachCondition.passedArguments file names g.params types args [inner.listOperand] [q.listOperand] &&
                q.goal.given.within inner.goal.given known file names g.params types args then
              some inner.goal.test
            else none
        else []
      | none => []
    | none => []

private theorem eachBindingTests_sound {file : File} {claims : Relations.ClaimCheck} {q : EachGoal}
    {inputs : Env} {items : List Result} {v : Result} (callees : CalleeEachChoices file claims)
    (listed : (inputs.lookup q.root.text).bind (·.project q.parts) = some (.list items))
    (member : v ∈ items) (owed : q.goal.given.value file inputs v = true) :
    (eachBindingTests file claims q).Sound file inputs v := by
  intro ctx env names known value type result models held said evaluated test used
  unfold eachBindingTests at used
  split at used <;> try contradiction
  rename_i key args call
  split at used <;> try contradiction
  rename_i g named
  split at used <;> try contradiction
  rename_i ready
  obtain ⟨c, inCallee, proof⟩ := List.mem_filterMap.mp used
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at proof
  obtain ⟨inner, parsed, proof⟩ := proof
  split at proof <;> try contradiction
  rename_i matched
  cases proof
  simp only [Bool.and_eq_true] at matched
  obtain ⟨values, arguments, body⟩ := Relations.call_runs call named evaluated
  obtain ⟨innerItems, read, holds⟩ := callees models.guards named ready arguments body inCallee matched.1.1 parsed
  have give : EachCondition.AllGive file (bindParams g.params values) v [inner.listOperand] [.list innerItems] :=
    ⟨inner.listGives.mpr read, trivial⟩
  have transferred := (EachCondition.passedArguments_gives held arguments matched.1.2 give).1
  have same := Result.list.inj (Option.some.inj ((q.listGives.mp transferred).symm.trans listed))
  cases same
  exact holds v member (EachCondition.Cond.within_sound held arguments said matched.2 owed)

def turnNames (f : FnDecl) (item acc : Name) : Names :=
  (item.text, .item []) :: ((inputNames f).filter (·.1 != item.text)).filter (·.1 != acc.text)

private def provesEachFold (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (q : EachGoal) : Bool :=
  match f.steps, f.returnValue with
  | [], .forValue item (.path root parts) collectionType acc _ body _ =>
    let ctx := ((RelationalReturns.inputs file f).bindUnknown item.text q.element).bindUnknown acc.text f.result.text
    let names := turnNames f item acc
    let facts := Relations.bindingFacts file claims
    let fuel := bodyDepth (body.steps.getD []) body.result
    root.text == q.root.text && parts.map Name.text == q.parts.map Name.text &&
      (choiceOf? file collectionType root.text).isNone && item.text != acc.text &&
      allows file claims facts q.goal noBindingTests fuel ctx names [] [] [[]] f.result.text (body.steps.getD []) body.result &&
      allows file claims facts { q.goal with given := .always } noBindingTests fuel ctx names [acc.text] [] [[]]
        f.result.text (body.steps.getD []) body.result
  | _, _ => false

private def provesEachUsingCalls (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (q : EachGoal) : Bool :=
  allows file claims (Relations.bindingFacts file claims) q.goal (eachBindingTests file claims q)
    (bodyDepth f.steps f.returnValue) (RelationalReturns.inputs file f) (inputNames f) [] [] [[]]
    f.result.text f.steps f.returnValue

/-- Check a choice for every item, either by folding or by using checked callees. -/
def provesEach (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (eachGoalFor file f c).any fun q => provesEachFold file claims f q || provesEachUsingCalls file claims f q

theorem turnNames_hold {file : File} {f : FnDecl} {args : List Result} {item acc : Name} {value state : Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params) (different : item.text ≠ acc.text) :
    (turnNames f item acc).Hold file (bindParams f.params args)
      ((acc.text, state) :: (item.text, value) :: bindParams f.params args) value := by
  have held := inputNames_hold nsd shapes value
  have dropped := Names.Hold.drop (name := acc.text) (q := state) (Names.Hold.drop (name := item.text) (q := value) held)
  refine ⟨nsd, fun name operand member => ?_⟩
  rcases List.mem_cons.mp member with head | rest
  · cases head
    exact ⟨value, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different],
      by simp [EachCondition.Operand.result, EachCondition.named, Result.project]⟩
  · exact dropped.2 name operand rest

private theorem provesEachFold_sound {file : File} {claims : Relations.ClaimCheck}
    {f : FnDecl} {q : EachGoal} {args items : List Result} {r : Result}
    (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params)
    (helpers : BindingModels file (Relations.bindingFacts file claims)) (callees : CalleeChoices file claims)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (listed : ((bindParams f.params args).lookup q.root.text).bind (·.project q.parts) = some (.list items))
    (checked : provesEachFold file claims f q = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∀ v ∈ items, q.goal.given.value file (bindParams f.params args) v = true → q.goal.test.eval (chosen r) = true := by
  unfold provesEachFold at checked
  split at checked <;> try contradiction
  rename_i item root parts collectionType acc initial body pos steps returned
  rw [steps, returned] at run
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨⟨⟨sameRoot, sameParts⟩, noChoice⟩, different⟩, gains⟩, keeps⟩ := checked
  cases run with
  | ret evaluated =>
    cases evaluated with
    | forValue _ collection cursor _ run =>
      have read : (RelationalGuards.Path.mk root.text (parts.map Name.text)).read (bindParams f.params args) = some (.list items) := by
        simp only [RelationalGuards.Path.read, sameRoot]
        rw [← show parts ++ [] = parts from List.append_nil parts]
        cases seen : (bindParams f.params args).lookup q.root.text with
        | none => simp [seen] at listed
        | some value =>
          simp only [seen, Option.bind_some] at listed ⊢
          exact (projectNames (b := q.parts)
            (by simp [RelationalGuards.Path.names, Function.comp_def, List.map_map, sameParts])).trans listed
      have pathRead : (RelationalGuards.Path.mk root.text ((parts ++ []).map Name.text)).read
          (bindParams f.params args) = some (.list items) := by simpa using read
      have values := RelationalGuards.read_evaluated_path (suffix := []) noChoice pathRead collection
      simp only [Result.project, Option.some.injEq] at values
      subst values
      simp only [ForCursor.ofResult, Option.some.injEq] at cursor
      subst cursor
      refine (EveryItem.folded
        (has := fun state v => q.goal.given.value file (bindParams f.params args) v = true →
          q.goal.test.eval (chosen state) = true) ?_ (fun _ member => member) run).1
      intro value state next member turn
      have held := turnNames_hold (item := item) (acc := acc) (value := value) (state := state) nsd shapes different
      have context := models.bindUnknown (name := item.text) (type := q.element) (r := value)
      have context := context.bindUnknown (name := acc.text) (type := f.result.text) (r := state)
      refine ⟨fun owed => allows_sound helpers callees owed noBindingTests_sound _ context held (by simp [Kept]) (by simp [TagFacts.Hold])
        ⟨[], by simp, by simp⟩ gains turn, ?_⟩
      intro previous _ known met
      exact allows_sound (goal := { q.goal with given := .always }) helpers callees (by rfl) noBindingTests_sound _ context held
        (by simpa [Kept] using known met) (by simp [TagFacts.Hold]) ⟨[], by simp, by simp⟩ keeps turn

/-- Use the checked quantified guarantees of a call at a decision. -/
def provesEachCall (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (q : EachGoal)
    (value : Value) : Bool :=
  (eachBindingTests file claims q (RelationalReturns.inputs file f) (inputNames f) [[]] value).any
    (·.implies q.goal.test)

theorem provesEachCall_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {q : EachGoal}
    {args items : List Result} {value : Value} {type : String} {r v : Result} (nsd : NoStoredDefinedOps file)
    (eachCallee : CalleeEachChoices file claims) (shapes : ShapeArgs file args f.params)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (listed : ((bindParams f.params args).lookup q.root.text).bind (·.project q.parts) = some (.list items))
    (member : v ∈ items) (owed : q.goal.given.value file (bindParams f.params args) v = true)
    (checked : provesEachCall file claims f q value = true)
    (run : SourceEvaluates file true (bindParams f.params args) value type r) :
    q.goal.test.eval (chosen r) = true := by
  obtain ⟨test, supported, implies⟩ := List.any_eq_true.mp checked
  exact Test.implies_sound implies (eachBindingTests_sound eachCallee listed member owed models
    (inputNames_hold nsd shapes v) ⟨[], by simp, by simp⟩ run test supported)

/-- A proved quantified choice guarantee holds for every item of the list. -/
theorem provesEach_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim}
    {args : List Result} {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (helpers : BindingModels file (Relations.bindingFacts file claims)) (callees : CalleeChoices file claims)
    (eachCallee : CalleeEachChoices file claims)
    (answers : EveryItem.Answers file f c args r) (checked : provesEach file claims f c = true)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ (each root : Name) (parts : List Name) (items : List Result),
      c.each = some ⟨each, .path root parts⟩ ∧ root.text ≠ "result" ∧
      ((bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) ∧
      ∀ v ∈ items, expressionTrue file ((each.text, v) :: ("result", r) :: bindParams f.params args) c = true := by
  obtain ⟨q, parsed, checked⟩ := (Option.any_eq_true ..).mp checked
  unfold eachGoalFor at parsed
  split at parsed <;> try contradiction
  rename_i each root parts written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨element, typed, test, tested, condition, given, parsed⟩ := parsed
  split at parsed <;> try contradiction
  rename_i distinct
  cases parsed
  simp only [Bool.and_eq_true, bne_iff_ne] at distinct
  obtain ⟨items, listed, itemShapes⟩ := EveryItem.inputItems listOK shapes typed
  refine ⟨each, root, parts, items, written, distinct.1, listed, fun v member => ?_⟩
  let env := (each.text, v) :: ("result", r) :: bindParams f.params args
  have result : env.lookup "result" = some r := by simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm distinct.2)]
  have conclusion := testOf_sound_at (f := { f with params := ⟨each, ⟨element, each.position⟩⟩ :: f.params })
    (env := env) shape result (fun tag notResult notParam => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at notParam
      simp [env, List.lookup_cons, BEq.comm (a := tag) (b := each.text), notParam.1, beq_eq_false_iff_ne.mpr notResult, absentInput _ _ _ notParam.2]) tested
  have satisfied : condition.value file (bindParams f.params args) v = true → test.eval (chosen r) = true := by
    intro owed
    simp only [Bool.or_eq_true] at checked
    rcases checked with fold | calls
    · exact provesEachFold_sound nsd shapes helpers callees models listed fold run v member owed
    · exact allows_sound helpers callees owed (eachBindingTests_sound eachCallee listed member owed) _
        models (inputNames_hold nsd shapes v) (by simp [Kept]) (by simp [TagFacts.Hold]) ⟨[], by simp, by simp⟩ calls run
  cases when : c.given with
  | none =>
    have always : condition = .always := by simpa [EveryItem.givenFor, when] using given.symm
    change expressionTrue file env c = true
    simp [expressionTrue, when, conclusion, satisfied (by simp [always, Cond.value])]
  | some guard =>
    have read : ((("result", r) :: bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) := by
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr distinct.1] using listed
    have verdict := condOf_sound (EachCondition.Reads.each f each.text args r v) listOK nsd shapes (itemShapes v member)
      ((answers.1 guard when).2 each root parts items written read v member) (by simpa [EveryItem.givenFor, when] using given)
    cases met : condition.value file (bindParams f.params args) v with
    | false => simp [expressionTrue, when, env, verdict, met, conclusion]
    | true => simp [expressionTrue, when, env, verdict, met, conclusion, satisfied met]

end ChoiceClaim

end Buttermilk.Verification
