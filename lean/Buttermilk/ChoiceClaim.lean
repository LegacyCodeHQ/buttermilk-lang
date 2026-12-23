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

/-- What a guarantee says of the choice returned. Each choice named has no parts. -/
inductive Test where
  | is (tag : String)
  | isnt (tag : String)
  | both (left right : Test)
  | either (left right : Test)

/-- The choice without parts that a value is. -/
def plain : Result → Option String
  | .tag name [] => some name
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
    ∀ {t : Test}, t.eval (plain r) = false → (t.refusal operand).value file inputs v = true
  | .is _, _ => rfl
  | .isnt tag, refused => by
    simp only [Test.eval, bne_eq_false_iff_eq] at refused
    have key : keyOf r = some (.tag tag) := by
      unfold plain at refused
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
        (choiceOf? file f.result.text tag.text).any (·.parts.isEmpty) then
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

/-- Whether what the steps return is a choice the test allows, where the condition holds. `kept`
holds the names of values that are. -/
private def allows (file : File) (claims : Relations.ClaimCheck) (facts : BindingFacts) (goal : Goal) :
    Nat → Context → Names → List String → Ways → String → List Step → Value → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, ctx, names, kept, known, type, .bind n t v :: rest, ret =>
    allows file claims facts goal fuel (ctx.bind file facts n t v) (names.bind file n.text t.text v)
      ((if allows file claims facts goal fuel ctx names kept known t.text [] v then [n.text] else []) ++ kept.filter (· != n.text))
      known type rest ret
  | fuel + 1, ctx, names, kept, known, type, [], ret =>
    known.refute goal.given ||
    (sideOf file names type ret).any (fun operand => known.refute (goal.test.refusal operand)) ||
    match ret with
    | .tag tag fields => goal.test.eval (if fields.isEmpty then some tag.text else none)
    | .path name [] => if (choiceOf? file type name.text).isSome then goal.test.eval (some name.text) else kept.contains name.text
    | .ifValue op left right operandType yes no _ =>
      allows file claims facts goal fuel (ctx.refine file operandType op.op true left right) names kept
          ((branchWays file names 64 op.op operandType left right true).both known) type (yes.steps.getD []) yes.result &&
        allows file claims facts goal fuel (ctx.refine file operandType op.op false left right) names kept
          ((branchWays file names 64 op.op operandType left right false).both known) type (no.steps.getD []) no.result
    | .matchValue subject [] arms _ =>
      arms.all fun arm => allows file claims facts goal fuel ctx names kept
        (Ways.both [armFact names subject.text arm.tag.text] known) type (arm.steps.getD []) arm.result
    | .forValue item _ collectionType acc initial body _ =>
      allows file claims facts goal fuel ctx names kept known type [] initial &&
        allows file claims facts goal fuel
          ((ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown acc.text type)
          ((names.filter (·.1 != item.text)).filter (·.1 != acc.text))
          (acc.text :: (kept.filter (· != item.text)).filter (· != acc.text)) known type (body.steps.getD []) body.result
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
  | _, _, _, _, _, _, _, _ => false

private def inputNames (f : FnDecl) : Names := f.params.map fun p => (p.name.text, .input p.name.text [])

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    allows file claims (Relations.bindingFacts file claims) goal (bodyDepth f.steps f.returnValue)
      (RelationalReturns.inputs file f) (inputNames f) [] [[]] f.result.text f.steps f.returnValue

/-- What a called function guarantees of the choice it returns holds of what a call to it returns.
The condition reads the arguments alone, so what stands for the result in it does not matter. -/
def CalleeChoices (file : File) (claims : Relations.ClaimCheck) : Prop :=
  ∀ {scope records assumptions key args g env types rs r c goal},
    GuardModels (records : RecordScope).guards env → file.fnNamed? key = some g →
    Relations.callReady file claims scope records assumptions key args g = true →
    SourceEvaluatesArgs file true env args types rs →
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
    c ∈ g.claims → claims g c = true → goalFor file g c = some goal →
    ∀ v, goal.given.value file (bindParams g.params rs) v = true → goal.test.eval (plain r) = true

private def Kept (test : Test) (env : Env) (kept : List String) : Prop :=
  ∀ name ∈ kept, ∃ q, env.lookup name = some q ∧ test.eval (plain q) = true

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

private theorem allows_sound {file : File} {claims : Relations.ClaimCheck} {facts : BindingFacts}
    (helpers : BindingModels file facts) (callees : CalleeChoices file claims) {goal : Goal} {inputs : Env} {v : Result}
    (owed : goal.given.value file inputs v = true) :
    ∀ fuel {ctx : Context} {env : Env} {names : Names} {kept : List String} {known : Ways} {type : String} {steps : List Step}
      {ret : Value} {r : Result}, ctx.Models env → names.Hold file inputs env v → Kept goal.test env kept → known.Hold file inputs v →
      allows file claims facts goal fuel ctx names kept known type steps ret = true →
      SourceEvaluatesBody file true env steps ret type r → goal.test.eval (plain r) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [allows] at ok
  | fuel + 1, ctx, env, names, kept, known, type, steps, ret, r, models, held, has, said, ok, run => by
    have again := @allows_sound file claims facts helpers callees goal inputs v owed fuel
    cases steps with
    | cons step rest =>
      cases step <;> simp only [allows] at ok <;> try contradiction
      rename_i n t value
      cases run with
      | bind evaluated body =>
        rename_i a
        refine again (models.bind helpers evaluated) (held.bind evaluated) ?_ said ok body
        intro name member
        rcases List.mem_append.mp member with added | old
        · split at added
          · rename_i proved
            cases List.mem_singleton.mp added
            exact ⟨a, by simp, again models held has said proved (.ret evaluated)⟩
          · cases added
        · exact has.bind name old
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
        cases refused : goal.test.eval (plain r) with
        | true => rfl
        | false =>
          have holds := Test.refusal_sound (inputs := inputs) (v := v) key refused
          rw [Ways.refute_sound ruled said] at holds
          contradiction
      · split at ok
        · cases ev with
          | tag evaluated =>
            generalize file.choicePartTypes _ _ = types at evaluated
            cases evaluated with
            | nil => simpa [plain] using ok
            | cons => simpa [plain] using ok
        · split at ok
          · rename_i isTag
            cases ev with
            | tagAlone _ => simpa [plain] using ok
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
              exact again (models.refine first second taken) held has ((branchWays_sound held _ first second taken).both said) ok.1 body
            · rename_i skipped
              have skipped := Bool.eq_false_iff.mpr skipped
              exact again (models.refine first second skipped) held has
                ((branchWays_sound held _ first second skipped).both said) ok.2 body
        · cases ev with
          | matchLocal _ subject found branch =>
            have tag := List.find?_some found
            simp only [beq_iff_eq] at tag
            exact again models held has (Ways.Hold.both ⟨_, List.mem_singleton_self _, armFact_sound held (tag ▸ subject)⟩ said)
              (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
          | matchGlobal _ missing _ _ found branch =>
            exact again models held has
              (Ways.Hold.both ⟨_, List.mem_singleton_self _, EachCondition.armFact_unread held missing⟩ said)
              (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
        · simp only [Bool.and_eq_true] at ok
          cases ev with
          | forValue _ _ _ first fold =>
            refine fold.keeps (holds := fun q => goal.test.eval (plain q) = true) (fun {value state next} met turn => ?_)
              (again models held has said ok.1 (.ret first))
            refine again models.bindUnknown.bindUnknown (Names.Hold.drop (Names.Hold.drop held)) ?_ said ok.2 turn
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

private theorem testOf_sound {file : File} {f : FnDecl} {args : List Result} {r : Result} (shape : HasShape file r f.result.text) :
    ∀ {c : Condition} {t : Test}, testOf file f c = some t →
      conditionValue file (("result", r) :: bindParams f.params args) c = some (t.eval (plain r)) := by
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
      have absent : (bindParams f.params args).lookup tag.text = none := absentInput _ _ _ notParam
      obtain ⟨name, fields, rfl⟩ := resultChoice (Option.isSome_of_any choice) shape
      have same : (plain (.tag name fields) == some tag.text) = decide (Result.tag name fields = .tag tag.text []) := by
        cases fields <;> simp [plain, Bool.beq_eq_decide_eq]
      cases comparison <;> simp at known <;> subst known <;>
        simp [conditionValue, claimValue, isResult, notResult, absent, List.lookup_cons, beq_eq_false_iff_ne.mpr, Result.project,
          ClaimValue.ofResult, compareClaim, Test.eval, same, bne]
    all_goals rename_i same; cases same
  | both a b left right | either a b left right =>
    intro t known
    simp only [testOf] at known
    split at known <;> try contradiction
    rename_i first second
    cases known
    simp [conditionValue, left first, right second, Test.eval]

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
  have names : (inputNames f).Hold file (bindParams f.params args) (bindParams f.params args) r := by
    refine ⟨nsd, fun name operand member => ?_⟩
    obtain ⟨param, declared, eq⟩ := List.mem_map.mp member
    cases eq
    obtain ⟨found, is⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome (p := (·.name.text == param.name.text)) |>.mpr ⟨param, declared, beq_self_eq_true _⟩)
    obtain ⟨q, seen, _⟩ := shapedParameter shapes is
    exact ⟨q, seen, by simp [Operand.result, EachCondition.named, Result.project, seen]⟩
  have answer := testOf_sound (args := args) shape tested
  have proved := fun owed => allows_sound (goal := ⟨test, cond⟩) helpers callees owed _ models names (by intro _ member; cases member)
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

end ChoiceClaim

end Buttermilk.Verification
