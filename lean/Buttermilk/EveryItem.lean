import Buttermilk.RelationalReturns

/-!
# A guarantee for every item of a list

`ensures result >= row.day for row in rows` (notebook: reference/verification, A
guarantee for every item). A fold over the list proves it with two comparisons of a
turn's result: one with the turn's own item, and one with the turn's start, so that
no later turn loses what an earlier one gained.
-/

namespace Buttermilk.Verification.EveryItem

open RelationalReturns (Context BindingModels provesBody provesBody_sound suffixes bodyDepth)

/-- The part `selected` of the result compares with the part `field` of every item of
the list that `root` and `parts` lead to. -/
structure Goal where
  root : Name
  parts : List Name
  selected : List Name
  comparison : Comparison
  field : List Name

/-- The type of the items of a list that a parameter, or a part of one, holds. -/
def itemType (file : File) (f : FnDecl) (root : Name) (parts : List Name) : Option String := do
  let list ← OrderingClaim.inputType file f.params root parts
  let { body := .list item _, .. } ← file.typeNamed? list | none
  return item.text

def goalFor (file : File) (f : FnDecl) (claim : Claim) : Option Goal :=
  match claim.each, claim.given, claim.holds with
  | some ⟨each, .path root parts⟩, none, .compare (.path subject selected) comparison (.path item field) =>
    if subject.text == "result" && each.text != "result" && root.text != "result" && item.text == each.text &&
        ((itemType file f root parts).bind (followParts file · field)).any (intBacked file) then
      some ⟨root, parts, selected, comparison, field⟩
    else none
  | _, _, _ => none

/-- What a result must be to one that has a comparison to have it too. -/
private def weaken : Comparison → Comparison
  | .lt | .le => .le
  | .gt | .ge => .ge
  | .eq | .ne => .eq

/-- A comparison of the same part of the result with a part of one name. -/
private def Goal.against (goal : Goal) (comparison : Comparison) (name : Name) (parts : List Name) :
    RelationalReturns.Goal :=
  ⟨⟨"result", name.position⟩, goal.selected, name, parts, .none, comparison⟩

private def Goal.of (goal : Goal) (selected : List Name) : Goal := { goal with selected }

private def Goal.isList (goal : Goal) (file : File) (type : String) : Value → Bool
  | .path head parts => head.text == goal.root.text && parts.map Name.text == goal.parts.map Name.text &&
      (choiceOf? file type head.text).isNone
  | _ => false

/-- Whether what the steps return has the comparison with every item. `covered` holds
the parts of names that have it. -/
private def covers (file : File) (facts : BindingFacts) (goal : Goal) (covered : List (Name × List Name))
    (ty : String) : Nat → Context → List Step → Value → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, .bind n t v :: rest, ret =>
    let paths := ([] :: suffixes goal.selected).filter fun path =>
      covers file facts (goal.of path) covered t.text fuel ctx [] v
    n.text != goal.root.text &&
      covers file facts goal (paths.map (fun path => (n, path)) ++ covered.filter (·.1.text != n.text)) ty fuel
        (ctx.bind file facts n t v) rest ret
  | fuel + 1, ctx, [], ret =>
    (covered.any fun (name, parts) =>
      provesBody file facts (goal.against (weaken goal.comparison) name parts) ty ctx ret []) ||
    match ret with
    | .ifValue op left right operandType yes no _ =>
      covers file facts goal covered ty fuel (ctx.refine file operandType op.op true left right) (yes.steps.getD []) yes.result &&
      covers file facts goal covered ty fuel (ctx.refine file operandType op.op false left right) (no.steps.getD []) no.result
    | .matchValue _ _ arms _ =>
      arms.all fun arm => covers file facts goal covered ty fuel ctx (arm.steps.getD []) arm.result
    | .forValue item collection collectionType acc initial body _ =>
      let turn := (ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown acc.text ty
      item.text != acc.text &&
      provesBody file facts (goal.against (weaken goal.comparison) acc goal.selected) ty turn body.result (body.steps.getD []) &&
      ((goal.isList file collectionType collection &&
          provesBody file facts (goal.against goal.comparison item goal.field) ty turn body.result (body.steps.getD [])) ||
        covers file facts goal covered ty fuel ctx [] initial)
    | _ => false
  | _, _, _, _ => false

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    covers file (Relations.bindingFacts file claims) goal [] f.result.text (bodyDepth f.steps f.returnValue)
      (RelationalReturns.inputs file f) f.steps f.returnValue

/-- The selected part of `r` has the comparison with the part of `item`. -/
def Goal.Covers (goal : Goal) (r item : Result) : Prop :=
  ∃ x y, r.project goal.selected = some (.number x) ∧ item.project goal.field = some (.number y) ∧
    Relations.compare goal.comparison x y = true

private theorem weaken_sound {comparison : Comparison} {x y z : Int}
    (first : Relations.compare (weaken comparison) x y = true) (second : Relations.compare comparison y z = true) :
    Relations.compare comparison x z = true := by
  cases comparison <;> simp [weaken, Relations.compare, RelationalGuards.compare] at * <;> omega

/-- A turn over the list gains its own item and loses none, so the fold ends with all. -/
private theorem folded {file : File} {env : Env} {item acc type : String} {body : ConditionalBranch Value}
    {items : List Result} {has : Result → Result → Prop}
    (turn : ∀ {value state next}, value ∈ items →
      SourceEvaluatesBody file true ((acc, state) :: (item, value) :: env) (body.steps.getD []) body.result type next →
        has next value ∧ ∀ v ∈ items, has state v → has next v) :
    ∀ {left state r}, (∀ v ∈ left, v ∈ items) →
      SourceEvaluatesFor file true env item acc body type (.items left) state r →
      (∀ v ∈ left, has r v) ∧ ∀ v ∈ items, has state v → has r v
  | [], _, _, _, run => by
    cases run with
    | done => exact ⟨by simp, fun _ _ known => known⟩
    | next advanced => simp [ForCursor.advance] at advanced
  | value :: left, _, _, within, run => by
    cases run with
    | done stopped => simp [ForCursor.advance] at stopped
    | next advanced first more =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advanced
      obtain ⟨rfl, rfl⟩ := advanced
      have here := within value (by simp)
      obtain ⟨gained, kept⟩ := turn here first
      obtain ⟨later, keeps⟩ := folded turn (fun v member => within v (by simp [member])) more
      refine ⟨fun v member => ?_, fun v member known => keeps v member (kept v member known)⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact keeps v here gained
      · exact later v member

private theorem against_read {goal : Goal} {comparison : Comparison} {name : Name} {parts : List Name} {env : Env}
    {q : Result} {x : Int} (found : env.lookup name.text = some q) (part : q.project parts = some (.number x)) :
    (goal.against comparison name parts).target.read env = some (.number x) := by
  simp only [Goal.against, RelationalReturns.Goal.target, RelationalGuards.Path.read, found, Option.bind_some]
  exact (projectNames (b := parts) (by simp [RelationalGuards.Path.names, Function.comp_def])).trans part

/-- Proving the comparison with a name's part gives it of the result. -/
private theorem against_sound {file : File} {facts : BindingFacts} (helpers : BindingModels file facts)
    {goal : Goal} {comparison : Comparison} {name : Name} {parts : List Name} {ctx : Context} {env : Env}
    {ty : String} {steps : List Step} {ret : Value} {q r : Result} {y : Int} (models : ctx.Models env)
    (found : env.lookup name.text = some q) (part : q.project parts = some (.number y))
    (proved : provesBody file facts (goal.against comparison name parts) ty ctx ret steps = true)
    (run : SourceEvaluatesBody file true env steps ret ty r) :
    ∃ x, r.project goal.selected = some (.number x) ∧ Relations.compare comparison x y = true := by
  obtain ⟨x, shift, result, amount, compared⟩ :=
    provesBody_sound helpers models (against_read found part) proved run
  have zero : 0 = shift := by simpa [Goal.against, RelationalOffsets.Offset.read] using amount
  exact ⟨x, result, by simpa [Goal.against, ← zero] using compared⟩

private def Covered (goal : Goal) (env : Env) (items : List Result) (covered : List (Name × List Name)) : Prop :=
  ∀ name parts, (name, parts) ∈ covered → ∃ q, env.lookup name.text = some q ∧
    ∀ v ∈ items, (goal.of parts).Covers q v

private theorem covers_sound {file : File} {facts : BindingFacts} (helpers : BindingModels file facts)
    {items : List Result} : ∀ fuel {goal : Goal} {covered ty ctx env steps ret r}, (ctx : Context).Models env →
      ((env : Env).lookup goal.root.text).bind (·.project goal.parts) = some (.list items) →
      (∀ v ∈ items, ∃ y, v.project goal.field = some (.number y)) → Covered goal env items covered →
      covers file facts goal covered ty fuel ctx steps ret = true →
      SourceEvaluatesBody file true env steps ret ty r → ∀ v ∈ items, goal.Covers r v
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [covers] at ok
  | fuel + 1, goal, covered, ty, ctx, env, steps, ret, r, models, list, numbers, held, ok, run => by
    cases steps with
    | cons step rest =>
      cases step <;> simp only [covers, Bool.and_eq_true, bne_iff_ne] at ok <;> try contradiction
      rename_i n t value
      cases run with
      | bind evaluated body =>
        rename_i a
        refine covers_sound helpers fuel (models.bind helpers evaluated) ?_ numbers ?_ ok.2 body
        · simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm ok.1)] using list
        · intro name parts member
          rcases List.mem_append.mp member with added | old
          · obtain ⟨path, proved, same⟩ := List.mem_map.mp added
            cases same
            exact ⟨a, by simp, covers_sound helpers fuel (goal := goal.of parts) models list numbers held
              (List.mem_filter.mp proved).2 (.ret evaluated)⟩
          · obtain ⟨old, other⟩ := List.mem_filter.mp old
            obtain ⟨q, found, has⟩ := held name parts old
            exact ⟨q, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp other)] using found, has⟩
    | nil =>
      simp only [covers, Bool.or_eq_true, List.any_eq_true] at ok
      rcases ok with ⟨⟨name, parts⟩, member, proved⟩ | ok
      · obtain ⟨q, found, has⟩ := held name parts member
        intro v present
        obtain ⟨y, z, part, itemPart, known⟩ := has v present
        obtain ⟨x, result, compared⟩ := against_sound helpers models found part proved run
        exact ⟨x, z, result, itemPart, weaken_sound compared known⟩
      · cases run with
        | ret ev =>
          split at ok <;> try contradiction
          · simp only [Bool.and_eq_true] at ok
            cases ev with
            | ifValue _ first second body =>
              dsimp only at body
              split at body
              · rename_i taken
                exact covers_sound helpers fuel (models.refine first second taken) list numbers held ok.1 body
              · rename_i skipped
                exact covers_sound helpers fuel (models.refine first second (by simpa using skipped)) list numbers held ok.2 body
          · cases ev with
            | matchLocal _ _ found branch | matchGlobal _ _ _ _ found branch =>
              exact covers_sound helpers fuel models list numbers held
                (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
          · rename_i item collection collectionType acc initial body _
            simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at ok
            obtain ⟨⟨different, keeps⟩, ok⟩ := ok
            have turnModels : ∀ value state, ((ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown
                acc.text ty).Models ((acc.text, state) :: (item.text, value) :: env) :=
              fun _ _ => models.bindUnknown.bindUnknown
            have kept : ∀ {value state next}, SourceEvaluatesBody file true ((acc.text, state) :: (item.text, value) :: env)
                (body.steps.getD []) body.result ty next → ∀ v, goal.Covers state v → goal.Covers next v := by
              intro value state next turn v known
              obtain ⟨y, z, part, itemPart, known⟩ := known
              obtain ⟨x, result, compared⟩ := against_sound helpers (turnModels value state) (by simp) part keeps turn
              exact ⟨x, z, result, itemPart, weaken_sound compared known⟩
            cases ev with
            | forValue _ evaluated cursor first fold =>
              rcases ok with ⟨same, gains⟩ | starts
              · unfold Goal.isList at same
                split at same <;> try contradiction
                rename_i head parts
                simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at same
                obtain ⟨⟨sameRoot, sameParts⟩, noChoice⟩ := same
                have read : (RelationalGuards.Path.mk head.text ((parts ++ []).map Name.text)).read env = some (.list items) := by
                  cases bound : env.lookup goal.root.text with
                  | none => simp [bound] at list
                  | some base =>
                    simp only [bound, Option.bind_some] at list
                    simp only [RelationalGuards.Path.read, sameRoot, bound, Option.bind_some]
                    exact (projectNames (b := goal.parts)
                      (by simp [RelationalGuards.Path.names, Function.comp_def, sameParts])).trans list
                have values := RelationalGuards.read_evaluated_path (suffix := []) noChoice read evaluated
                simp only [Result.project, Option.some.injEq] at values
                subst values
                simp only [ForCursor.ofResult, Option.some.injEq] at cursor
                subst cursor
                refine (folded (has := goal.Covers) ?_ (fun _ member => member) fold).1
                intro value state next member turn
                refine ⟨?_, fun v _ => kept turn v⟩
                obtain ⟨y, part⟩ := numbers value member
                obtain ⟨x, result, compared⟩ := against_sound helpers (turnModels value state)
                  (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different]) part gains turn
                exact ⟨x, y, result, part, compared⟩
              · exact fold.keeps (holds := fun q => ∀ v ∈ items, goal.Covers q v)
                  (fun known turn v member => kept turn v (known v member))
                  (covers_sound helpers fuel models list numbers held starts (.ret first))

private theorem shapeItem {file : File} {type : String} : ∀ {items : List Result}, ShapeItems file items type →
    ∀ v ∈ items, HasShape file v type
  | _, .cons first rest, v, member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact first
    · exact shapeItem rest v member

/-- The list a goal is about is one, and the part compared of each item is a number. -/
private theorem inputItems {file : File} {f : FnDecl} {root : Name} {parts field : List Name} {args : List Result}
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (typed : ((itemType file f root parts).bind (followParts file · field)).any (intBacked file) = true) :
    ∃ items, ((bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) ∧
      ∀ v ∈ items, ∃ y, v.project field = some (.number y) := by
  cases element : itemType file f root parts with
  | none => simp [element] at typed
  | some item =>
    simp only [element, Option.bind_some] at typed
    unfold itemType at element
    simp only [Option.bind_eq_bind, Option.pure_def] at element
    obtain ⟨list, input, element⟩ := Option.bind_eq_some_iff.mp element
    obtain ⟨decl, named, element⟩ := Option.bind_eq_some_iff.mp element
    split at element <;> try contradiction
    rename_i itemName nonEmpty body
    simp only [Option.some.injEq] at element
    subst element
    unfold OrderingClaim.inputType at input
    cases found : f.params.find? (·.name.text == root.text) with
    | none => simp [found] at input
    | some param =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at input
      obtain ⟨r, seen, shaped⟩ := shapedParameter shapes found
      obtain ⟨value, projected, listShape⟩ := project_shape file listOK parts r _ _ shaped input
      cases follow : followParts file itemName.text field with
      | none => simp [follow] at typed
      | some number =>
        simp only [follow, Option.any_some] at typed
        have isList : ∃ items, value = .list items ∧ ShapeItems file items itemName.text := by
          cases listShape with
          | list named' body' _ items => rw [named] at named'; cases named'; simp at body'; exact ⟨_, rfl, body'.1 ▸ items⟩
          | range item _ _ _ => simp [File.rangeItem?, named] at item
          | number named' body' _ | text named' body' _ | parts named' body' _ | tag named' body' _ _ =>
            rw [named] at named'; cases named'; simp at body'
        obtain ⟨items, rfl, itemShapes⟩ := isList
        refine ⟨items, by simp [seen, projected], fun v member => ?_⟩
        obtain ⟨part, read, partShape⟩ := project_shape file listOK field v _ _ (shapeItem itemShapes v member) follow
        obtain ⟨n, rfl⟩ := integerShape typed partShape
        exact ⟨n, read⟩

/-- What a proved guarantee says of every item. -/
theorem proves_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim} {args : List Result}
    {r : Result} (listOK : ListOK file) (helpers : BindingModels file (Relations.bindingFacts file claims))
    (checked : proves file claims f c = true) (shapes : ShapeArgs file args f.params)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ (goal : Goal) (each subject item : Name) (items : List Result),
      c.each = some ⟨each, .path goal.root goal.parts⟩ ∧ c.given = none ∧
      c.holds = .compare (.path subject goal.selected) goal.comparison (.path item goal.field) ∧
      subject.text = "result" ∧ each.text ≠ "result" ∧ goal.root.text ≠ "result" ∧ item.text = each.text ∧
      ((bindParams f.params args).lookup goal.root.text).bind (·.project goal.parts) = some (.list items) ∧
      ∀ v ∈ items, goal.Covers r v := by
  unfold proves goalFor at checked
  split at checked
  case h_2 => simp at checked
  rename_i each root parts subject selected comparison item field written plain holds
  split at checked
  case isFalse => simp at checked
  rename_i eligible
  simp only [Option.any_some] at checked
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at eligible
  obtain ⟨⟨⟨⟨isResult, eachName⟩, rootName⟩, itemName⟩, typed⟩ := eligible
  obtain ⟨items, list, numbers⟩ := inputItems listOK shapes typed
  exact ⟨⟨root, parts, selected, comparison, field⟩, each, subject, item, items, written, plain, holds, isResult,
    eachName, rootName, itemName, list,
    covers_sound helpers _ models list numbers (by intro _ _ member; cases member) checked run⟩

end Buttermilk.Verification.EveryItem
