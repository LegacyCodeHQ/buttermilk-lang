import Buttermilk.ChoiceClaim
import Buttermilk.RelationalGuards

/-! A matching list item establishes a numeric bound inside a selected choice.
Each later turn must still return that choice and respect the bound. -/

namespace Buttermilk.Verification.ChoiceOrderFold

open EachCondition (Cond Names Ways branchWays branchWays_sound)
open RelationalReturns (Context BindingModels provesBody provesBody_sound bodyDepth)
open RelationalGuards (Path)

structure Guard where
  resultName : Name
  tag : Name
  field : Name
  payloadParts : List Name
  itemName : Name
  itemParts : List Name
  order : Comparison
  condition : Condition
  payloadType : String

private def guardFor (file : File) (f : FnDecl) (c : Claim) : Option Guard := do
  let some each := c.each | none
  let some (.both (.compare (.path named []) .eq (.path tag [])) condition) := c.given | none
  let .compare (.path subject (field :: payloadParts)) order (.path item itemParts) := c.holds | none
  let some choice := choiceOf? file f.result.text tag.text | none
  let some part := choice.parts.find? (·.name.text == field.text) | none
  if named.text == "result" && subject.text == "result" && item.text == each.item.text &&
      item.text != "result" && tag.text != "result" && tag.text != item.text &&
      !f.params.any (·.name.text == tag.text) &&
      (followParts file part.type.text payloadParts).any (intBacked file) &&
      (order == .le || order == .ge) then
    some ⟨named, tag, field, payloadParts, item, itemParts, order, condition, part.type.text⟩
  else none

/-- Read a guarded payload only in the choice whose payload it is. -/
def itemTrue (file : File) (f : FnDecl) (env : Env) (c : Claim) : Bool :=
  ((guardFor file f c).isSome && c.given.bind (conditionValue file env) == some false) ||
    expressionTrue file env c

theorem itemTrue_of_expression {file : File} {f : FnDecl} {env : Env} {c : Claim}
    (holds : expressionTrue file env c = true) : itemTrue file f env c = true := by
  simp [itemTrue, holds]

structure Goal where
  guard : Guard
  root : Name
  parts : List Name
  element : String
  given : Cond

private def goalFor (file : File) (f : FnDecl) (c : Claim) : Option Goal :=
  match c.each with
  | some ⟨binder, .path root parts⟩ => do
    let guard ← guardFor file f c
    let element ← EveryItem.itemType file f root parts
    let given ← EachCondition.condOf file f binder.text element guard.condition
    if root.text != "result" && (followParts file element guard.itemParts).any (intBacked file) then
      some ⟨guard, root, parts, element, given⟩
    else none
  | _ => none

private def Guard.relation (g : Guard) (name : Name) (parts : List Name) : RelationalReturns.Goal :=
  ⟨g.resultName, [], name, parts, .none, g.order⟩

private def Guard.covers (g : Guard) (r : Result) (bound : Int) : Prop :=
  ∃ fields n, r = .tag g.tag.text fields ∧ r.project (g.field :: g.payloadParts) = some (.number n) ∧
    Relations.compare g.order n bound = true

/-- Check a turn against either the current item or the previous accumulator.
Being in the selected arm of a match is also evidence for the accumulator's tag. -/
private def turn (file : File) (facts : BindingFacts) (g : Guard) (cond : Cond)
    (acc : Name) (ty : String) (bound : RelationalReturns.Goal) (names : Names) :
    Nat → Context → Ways → Bool → Value → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, ctx, known, tagged, value =>
    known.refute cond ||
    match value with
    | .tag tag fields =>
      tag.text == g.tag.text &&
        (RelationalGuards.fieldSite g.field fields (file.choicePartTypes ty tag.text)).any fun (payload, type) =>
          type == g.payloadType &&
            provesBody file facts { bound with selected := g.payloadParts } type ctx payload []
    | .path name [] =>
      name.text == acc.text && tagged && (choiceOf? file ty name.text).isNone &&
        RelationalReturns.provesPath file bound ty ctx name (g.field :: g.payloadParts)
    | .ifValue op left right operandType yes no _ =>
      (yes.steps.getD []).isEmpty && (no.steps.getD []).isEmpty &&
        turn file facts g cond acc ty bound names fuel (ctx.refine file operandType op.op true left right)
          ((branchWays file names 64 op.op operandType left right true).both known) tagged yes.result &&
        turn file facts g cond acc ty bound names fuel (ctx.refine file operandType op.op false left right)
          ((branchWays file names 64 op.op operandType left right false).both known) tagged no.result
    | .matchValue subject [] arms _ =>
      subject.text == acc.text && arms.all (fun arm =>
        (tagged && arm.tag.text != g.tag.text) ||
          (arm.steps.getD []).isEmpty &&
          turn file facts g cond acc ty bound names fuel ctx known (arm.tag.text == g.tag.text) arm.result)
    | _ => false

private def fold (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (q : Goal) : Bool :=
  match f.steps, f.returnValue with
  | [], .forValue item (.path root parts) collectionType acc _ body _ =>
    let ctx := ((RelationalReturns.inputs file f).bindUnknown item.text q.element).bindUnknown acc.text f.result.text
    let names := ChoiceClaim.turnNames f item acc
    let facts := Relations.bindingFacts file claims
    let fuel := bodyDepth [] body.result
    root.text == q.root.text && EveryItem.sameParts parts q.parts &&
      (choiceOf? file collectionType root.text).isNone && item.text != acc.text &&
      (body.steps.getD []).isEmpty &&
      turn file facts q.guard q.given acc f.result.text (q.guard.relation item q.guard.itemParts)
        names fuel ctx [[]] false body.result &&
      turn file facts q.guard .always acc f.result.text (q.guard.relation acc (q.guard.field :: q.guard.payloadParts))
        names fuel ctx [[]] true body.result
  | _, _ => false

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any (fold file claims f)

private def Tagged (g : Guard) (env : Env) (acc : Name) : Prop :=
  ∃ fields, env.lookup acc.text = some (.tag g.tag.text fields)

private theorem readPart {env : Env} {name : Name} {parts : List Name} {r v : Result}
    (found : env.lookup name.text = some r) :
    (Path.mk name.text (parts.map Name.text)).read env = some v ↔ r.project parts = some v := by
  simp only [RelationalGuards.Path.read, found, Option.bind_some]
  rw [projectNames (b := parts) (by simp [RelationalGuards.Path.names, Function.comp_def])]

private theorem turn_sound {file : File} {facts : BindingFacts} {g : Guard} {cond : Cond}
    {acc : Name} {ty : String} {bound : RelationalReturns.Goal} {names : Names}
    {inputs : Env} {v : Result} {limit : Int}
    (helpers : BindingModels file facts)
    (noOffset : bound.offset = .none) (sameOrder : bound.comparison = g.order)
    (owed : cond.value file inputs v = true) :
    ∀ fuel {ctx : Context} {env : Env} {known : Ways} {tagged : Bool} {value : Value} {r : Result},
      ctx.Models env → names.Hold file inputs env v → known.Hold file inputs v →
      (env.lookup acc.text).isSome = true → (tagged = true → Tagged g env acc) → bound.target.read env = some (.number limit) →
      turn file facts g cond acc ty bound names fuel ctx known tagged value = true →
      SourceEvaluates file true env value ty r → g.covers r limit
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [turn] at h
  | fuel + 1, ctx, env, known, tagged, value, r, models, held, said, accBound, tagFact, right, h, run => by
    have again := @turn_sound file facts g cond acc ty bound names inputs v limit helpers noOffset sameOrder owed fuel
    simp only [turn, Bool.or_eq_true] at h
    rcases h with refuted | h
    · rw [Ways.refute_sound refuted said] at owed
      contradiction
    · split at h <;> try contradiction
      · rename_i tag written
        obtain ⟨tagName, payloadSite⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨⟨payload, type⟩, found, checked⟩ := (Option.any_eq_true ..).mp payloadSite
        obtain ⟨sameType, ordered⟩ := Bool.and_eq_true_iff.mp checked
        have tagName := beq_iff_eq.mp tagName
        have sameType := beq_iff_eq.mp sameType
        change type = g.payloadType at sameType
        subst type
        cases run with
        | tag fields =>
          obtain ⟨_, read, evaluated⟩ := RelationalGuards.fieldSite_sound fields found
          obtain ⟨n, shift, number, shiftRead, comparison⟩ := provesBody_sound
            (goal := { bound with selected := g.payloadParts }) helpers models right ordered (.ret evaluated)
          simp [noOffset, RelationalOffsets.Offset.read] at shiftRead
          refine ⟨_, n, by rw [tagName], ?_, ?_⟩
          · simp [Result.project, read, number]
          · simpa [← shiftRead, sameOrder] using comparison
      · rename_i name
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨⟨isAcc, tagged⟩, localName⟩, compared⟩ := h
        obtain ⟨fields, lookup⟩ := tagFact tagged
        have seen : env.lookup name.text = some (.tag g.tag.text fields) := by simpa [isAcc] using lookup
        obtain ⟨_, n, projected, comparison⟩ := RelationalReturns.provesPath_read models right compared
        have fieldNumber := (readPart seen).mp projected
        cases run with
        | tagAlone found => simp [found] at localName
        | param _ actual value _ =>
          rw [seen] at actual
          cases actual
          simp only [Result.project, Option.some.injEq] at value
          subst value
          exact ⟨fields, n, rfl, fieldNumber, by simpa [sameOrder] using comparison⟩
        | value _ missing _ _ _ _ => rw [seen] at missing; contradiction
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨yesEmpty, noEmpty⟩, yes⟩, no⟩ := h
        cases run with
        | ifValue _ first second branch =>
          dsimp only at branch
          split at branch
          · rename_i yesTaken
            rw [List.isEmpty_iff.mp yesEmpty] at branch
            cases branch with
            | ret returned =>
              exact again (models.refine first second yesTaken) held
                ((branchWays_sound held _ first second yesTaken).both said) accBound tagFact right yes returned
          · rename_i noTaken
            have skipped := Bool.eq_false_iff.mpr noTaken
            rw [List.isEmpty_iff.mp noEmpty] at branch
            cases branch with
            | ret returned =>
              exact again (models.refine first second skipped) held
                ((branchWays_sound held _ first second skipped).both said) accBound tagFact right no returned
      · rename_i subject arms _
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨isAcc, checks⟩ := h
        cases run with
        | matchLocal _ actual found branch =>
          have matched := List.find?_some found
          simp only [beq_iff_eq] at matched
          have checked := checks _ (List.mem_of_find?_eq_some found)
          simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at checked
          rcases checked with ⟨prior, apart⟩ | ⟨empty, openArm⟩
          · obtain ⟨_, lookup⟩ := tagFact prior
            rw [isAcc, lookup] at actual
            cases actual
            exact absurd matched apart
          · rw [List.isEmpty_iff.mp empty] at branch
            cases branch with
            | ret returned =>
              exact again models held said accBound (fun equal => ⟨_, by
                simpa [isAcc, ← matched, beq_iff_eq.mp equal] using actual⟩) right openArm returned
        | matchGlobal _ missing _ _ _ _ =>
          rw [← isAcc, missing] at accBound
          contradiction

private theorem compare_trans {order : Comparison} (valid : order = .le ∨ order = .ge) {x y z : Int}
    (first : Relations.compare order x y = true) (second : Relations.compare order y z = true) :
    Relations.compare order x z = true := by
  rcases valid with rfl | rfl <;> simp [Relations.compare, RelationalGuards.compare] at * <;> omega

private theorem fold_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {q : Goal}
    {args items : List Result} {r : Result}
    (helpers : BindingModels file (Relations.bindingFacts file claims)) (nsd : NoStoredDefinedOps file)
    (shapes : ShapeArgs file args f.params)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (listed : ((bindParams f.params args).lookup q.root.text).bind (·.project q.parts) = some (.list items))
    (number : ∀ v ∈ items, ∃ z, v.project q.guard.itemParts = some (.number z))
    (order : q.guard.order = .le ∨ q.guard.order = .ge)
    (checked : fold file claims f q = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∀ v ∈ items, q.given.value file (bindParams f.params args) v = true →
      ∃ bound, v.project q.guard.itemParts = some (.number bound) ∧ q.guard.covers r bound := by
  unfold fold at checked
  split at checked <;> try contradiction
  rename_i item root parts collectionType acc initial body pos steps returned
  rw [steps, returned] at run
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨⟨⟨⟨sameRoot, partsAgree⟩, noChoice⟩, different⟩, empty⟩, gains⟩, keeps⟩ := checked
  cases run with
  | ret evaluated =>
    cases evaluated with
    | forValue _ collection cursor _ run =>
      have seen : (RelationalGuards.Path.mk root.text ((parts ++ []).map Name.text)).read
          (bindParams f.params args) = some (.list items) := by
        simp only [RelationalGuards.Path.read, sameRoot]
        unfold EveryItem.sameParts at partsAgree
        simp only [beq_iff_eq] at partsAgree
        cases lookup : (bindParams f.params args).lookup q.root.text with
        | none => simp [lookup] at listed
        | some value =>
          simp only [lookup, Option.bind_some] at listed ⊢
          exact (projectNames (b := q.parts)
            (by simp [RelationalGuards.Path.names, Function.comp_def, List.map_map, partsAgree])).trans listed
      have values := RelationalGuards.read_evaluated_path (suffix := []) noChoice seen collection
      simp only [Result.project, Option.some.injEq] at values
      subst values
      simp only [ForCursor.ofResult, Option.some.injEq] at cursor
      subst cursor
      refine (EveryItem.folded
        (has := fun state v => q.given.value file (bindParams f.params args) v = true →
          ∃ z, v.project q.guard.itemParts = some (.number z) ∧ q.guard.covers state z)
        ?_ (fun _ member => member) run).1
      intro value state next member one
      rw [List.isEmpty_iff.mp empty] at one
      cases one with
      | ret one =>
        have held := ChoiceClaim.turnNames_hold (item := item) (acc := acc) (value := value) (state := state) nsd shapes different
        have context := models.bindUnknown (name := item.text) (type := q.element) (r := value)
        have context := context.bindUnknown (name := acc.text) (type := f.result.text) (r := state)
        have here : (((acc.text, state) :: (item.text, value) :: bindParams f.params args : Env).lookup acc.text) = some state := by simp
        refine ⟨?_, ?_⟩
        · intro owed
          obtain ⟨z, projected⟩ := number value member
          have own : (((acc.text, state) :: (item.text, value) :: bindParams f.params args : Env).lookup item.text) = some value := by
            simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different]
          exact ⟨z, projected, turn_sound (bound := q.guard.relation item q.guard.itemParts) helpers rfl rfl owed _
            context held ⟨[], by simp, by simp⟩ (by simp [here]) (by simp)
            ((readPart own).mpr projected) gains one⟩
        · intro prior _ known owed
          obtain ⟨z, projected, fields, old, tagged, part, compared⟩ := known owed
          have previous := turn_sound (bound := q.guard.relation acc (q.guard.field :: q.guard.payloadParts)) helpers rfl rfl (rfl : Cond.value file _ value .always = true) _
            context held ⟨[], by simp, by simp⟩ (by simp [here]) (fun _ => ⟨fields, by rw [here, tagged]⟩)
            ((readPart here).mpr part) keeps one
          obtain ⟨newFields, amount, chosen, value, preserved⟩ := previous
          exact ⟨z, projected, newFields, amount, chosen, value, compare_trans order preserved compared⟩

private theorem guardFor_details {file : File} {f : FnDecl} {c : Claim} {g : Guard}
    (parsed : guardFor file f c = some g) :
    c.given = some (.both (.compare (.path g.resultName []) .eq (.path g.tag [])) g.condition) ∧
    g.resultName.text = "result" ∧
    (∃ subject, subject.text = "result" ∧
      c.holds = .compare (.path subject (g.field :: g.payloadParts)) g.order (.path g.itemName g.itemParts)) ∧
    (∃ each, c.each = some each ∧ each.item.text = g.itemName.text) ∧
    g.itemName.text ≠ "result" ∧ g.tag.text ≠ "result" ∧ g.tag.text ≠ g.itemName.text ∧
    f.params.any (·.name.text == g.tag.text) = false ∧
    (choiceOf? file f.result.text g.tag.text).isSome = true ∧ (g.order = .le ∨ g.order = .ge) := by
  unfold guardFor at parsed
  split at parsed <;> try contradiction
  rename_i each written
  split at parsed <;> try contradiction
  rename_i named tag condition guard
  split at parsed <;> try contradiction
  rename_i subject field payloadParts order item parts goal
  split at parsed <;> try contradiction
  rename_i choice declared
  split at parsed <;> try contradiction
  rename_i part found
  split at parsed <;> try contradiction
  rename_i eligible
  cases parsed
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_true] at eligible
  rcases eligible with ⟨⟨⟨⟨⟨⟨⟨⟨named, subjectName⟩, itemName⟩, notItem⟩, notTag⟩, apart⟩, unbound⟩, _⟩, order⟩
  exact ⟨guard, named, ⟨subject, subjectName, goal⟩, ⟨each, written, itemName.symm⟩,
    notItem, notTag, apart, unbound, by simp [declared], order⟩

/-- The selected payload satisfies its order for every matching item. -/
theorem proves_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim}
    {args : List Result} {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (helpers : BindingModels file (Relations.bindingFacts file claims))
    (answers : EveryItem.Answers file f c args r) (checked : proves file claims f c = true)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ (each root : Name) (parts : List Name) (items : List Result),
      c.each = some ⟨each, .path root parts⟩ ∧ root.text ≠ "result" ∧
      ((bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) ∧
      ∀ v ∈ items, itemTrue file f ((each.text, v) :: ("result", r) :: bindParams f.params args) c = true := by
  obtain ⟨q, parsed, checked⟩ := (Option.any_eq_true ..).mp checked
  unfold goalFor at parsed
  split at parsed <;> try contradiction
  rename_i each root parts written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨g, guard, element, typed, cond, given, parsed⟩ := parsed
  split at parsed <;> try contradiction
  rename_i eligible
  cases parsed
  simp only [Bool.and_eq_true, bne_iff_ne] at eligible
  obtain ⟨tagGuard, named, ⟨subject, subjectName, holds⟩, ⟨binder, source, sameItem⟩,
    notItem, notTag, apart, unbound, choice, order⟩ := guardFor_details guard
  have same : each.text = g.itemName.text := by rw [written] at source; cases source; exact sameItem
  obtain ⟨items, listed, itemShapes⟩ := EveryItem.inputItems listOK shapes typed
  have number : ∀ v ∈ items, ∃ z, v.project g.itemParts = some (.number z) := by
    intro v member
    obtain ⟨type, field, numeric⟩ := (Option.any_eq_true ..).mp eligible.2
    obtain ⟨part, projected, shape⟩ := project_shape file listOK _ _ _ _ (itemShapes v member) field
    obtain ⟨n, rfl⟩ := integerShape numeric shape
    exact ⟨n, projected⟩
  refine ⟨each, root, parts, items, written, eligible.1, listed, fun v member => ?_⟩
  let env := (each.text, v) :: ("result", r) :: bindParams f.params args
  have value : env.lookup "result" = some r := by
    simp [env, List.lookup_cons, same, beq_eq_false_iff_ne.mpr notItem.symm]
  have noTag : env.lookup g.tag.text = none := by
    simp [env, List.lookup_cons, same, beq_eq_false_iff_ne.mpr notTag, beq_eq_false_iff_ne.mpr apart,
      absentInput _ _ _ unbound]
  have read : ((("result", r) :: bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) := by
    simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr eligible.1] using listed
  have conditionAnswers : EachCondition.ConditionAnswers file env g.condition := by
    intro a cmp b inside
    exact (answers.1 _ tagGuard).2 each root parts items written read v member a cmp b
      (by simp [Condition.comparisons, inside])
  have givenValue := EachCondition.condOf_sound (EachCondition.Reads.each f each.text args r v) listOK nsd
    shapes (itemShapes v member) conditionAnswers given
  have taggedValue : ∃ actual fields, r = .tag actual fields ∧
      conditionValue file env (.compare (.path g.resultName []) .eq (.path g.tag [])) =
        some (decide (actual = g.tag.text)) := by
    obtain ⟨actual, fields, eq⟩ := resultChoice choice shape
    refine ⟨actual, fields, eq, ?_⟩
    simp [conditionValue, claimValue, named, value, noTag, Result.project, eq, ClaimValue.ofResult, compareClaim]
  obtain ⟨actual, fields, result, tagValue⟩ := taggedValue
  change conditionValue file env g.condition = _ at givenValue
  have combined : conditionValue file env (.both (.compare (.path g.resultName []) .eq (.path g.tag [])) g.condition) =
      some (decide (actual = g.tag.text) && cond.value file (bindParams f.params args) v) := by
    change (match conditionValue file env (.compare (.path g.resultName []) .eq (.path g.tag [])),
        conditionValue file env g.condition with
      | some a, some b => some (a && b)
      | _, _ => none) = _
    rw [tagValue, givenValue]
  change itemTrue file f env c = true
  cases relevant : cond.value file (bindParams f.params args) v with
  | false =>
    simp [itemTrue, guard, tagGuard, combined, relevant]
  | true =>
    obtain ⟨z, input, payload, n, chosen, output, compared⟩ :=
      fold_sound helpers nsd shapes models listed number order checked run v member relevant
    have selected : actual = g.tag.text := by rw [result] at chosen; exact Result.tag.inj chosen |>.1
    have lookup : env.lookup g.itemName.text = some v := by simp [env, same]
    have numeric : conditionValue file env c.holds = some true := by
      rw [holds]
      simp [conditionValue, claimValue, subjectName, value, output, lookup, input, ClaimValue.ofResult]
      rcases order with le | ge <;> simp_all [compareClaim, Relations.compare, RelationalGuards.compare]
    apply itemTrue_of_expression
    simp [expressionTrue, tagGuard, combined, relevant, selected, numeric]

end Buttermilk.Verification.ChoiceOrderFold
