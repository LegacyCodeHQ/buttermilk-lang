import Buttermilk.RelationalReturns
import Buttermilk.EachCondition
import Buttermilk.Determinism

/-!
# A guarantee for every item of a list

`ensures result >= row.day for row in rows` (notebook: reference/verification, A
guarantee for every item). A fold over the list proves it with two comparisons of a
turn's result: one with the turn's own item, and one with the turn's start, so that
no later turn loses what an earlier one gained. After `when`, a turn may skip an item
where what its branches say rules the condition out (`EachCondition`). A call has the
guarantee when the function called does, or when its result compares with an argument
that has it. The comparison can be with a call, `ownEstimate(rows, launch)`: a turn has
it where it makes the same call, which gives the same value.

A guarantee about no list, `ensures result >= workDone(milestone, today)`, is proved the
same way: what is returned has it where it is that call, or compares with it.
-/

namespace Buttermilk.Verification.EveryItem

open EachCondition (Operand AllGive writtenArguments sameArguments passedArguments Cond Names Ways condOf condOf_sound branchWays armFact branchWays_sound armFact_sound)
open RelationalReturns (Context BindingModels provesBody provesBody_sound suffixes bodyDepth)

/-- What the result is compared with: a part of the item, a part of an input, or a call given operands. -/
inductive Right where
  | part (field : List Name)
  | input (name : Name) (parts : List Name)
  | call (fn : String) (args : List Operand)

/-- The inputs it reads. -/
def Right.inputs : Right → List String
  | .part _ => []
  | .input name _ => [name.text]
  | .call _ args => args.flatMap fun | .input name _ => [name] | _ => []

/-- It is the number `y` for an item. -/
def Right.Gives (file : File) (inputs : Env) (item : Result) : Right → Int → Prop
  | .part field, y => item.project field = some (.number y)
  | .input name parts, y => (inputs.lookup name.text).bind (·.project parts) = some (.number y)
  | .call fn args, y => ∃ g rs, file.fnNamed? fn = some g ∧ AllGive file inputs item args rs ∧
      SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text (.number y)

/-- The part `selected` of the result compares with the `right` side of every item of
the list `over` leads to: a parameter, and parts of it. Without a list, the right side
reads no item. -/
structure Goal where
  over : Option (Name × List Name)
  selected : List Name
  comparison : Comparison
  right : Right
  /-- Which items it is about. -/
  given : Cond

/-- The type of the items of a list that a parameter, or a part of one, holds. -/
def itemType (file : File) (f : FnDecl) (root : Name) (parts : List Name) : Option String := do
  let list ← OrderingClaim.inputType file f.params root parts
  let { body := .list item _, .. } ← file.typeNamed? list | none
  return item.text

/-- Which items a guarantee is about: every one, without `when`. -/
def givenFor (file : File) (f : FnDecl) (item type : String) : Option Condition → Option Cond
  | none => some .always
  | some condition => condOf file f item type condition

/-- The right side of a guarantee about items of a type. -/
def rightFor (file : File) (f : FnDecl) (each type : String) : Value → Option Right
  | .path item field =>
    if item.text == each then
      if (followParts file type field).any (intBacked file) then some (.part field) else none
    else if item.text != "result" && (OrderingClaim.inputType file f.params item field).any (intBacked file) then
      some (.input item field)
    else none
  | .call fn args =>
    match file.fnNamed? fn.text with
    | none => none
    | some g =>
      if !g.entry && intBacked file g.result.text then
        (writtenArguments file f each args (g.params.map (·.type.text))).map (.call fn.text)
      else none
  | _ => none

/-- Whether a guarantee about no list is one this proof takes: it compares with a call, or with
an input under a condition. Without a condition, the ordering proof takes an input. -/
private def alone (condition : Option Condition) : Value → Bool
  | .call .. => true
  | .path head _ => condition.isSome && head.text != "result"
  | _ => false

def goalFor (file : File) (f : FnDecl) (claim : Claim) : Option Goal :=
  match claim.each, claim.holds with
  | some ⟨each, .path root parts⟩, .compare (.path subject selected) comparison written =>
    match itemType file f root parts with
    | none => none
    | some type =>
      match givenFor file f each.text type claim.given, rightFor file f each.text type written with
      | some given, some right =>
        if subject.text == "result" && each.text != "result" && root.text != "result" &&
            (followParts file f.result.text selected).any (intBacked file) &&
            (given.inputs ++ right.inputs).all (fun name => (f.params.find? (·.name.text == name)).isSome) then
          some ⟨some (root, parts), selected, comparison, right, given⟩
        else none
      | _, _ => none
  | none, .compare (.path subject selected) comparison written =>
    if alone claim.given written then
    match givenFor file f "result" f.result.text claim.given, rightFor file f "result" f.result.text written with
    | some given, some right =>
      if subject.text == "result" && (followParts file f.result.text selected).any (intBacked file) && given.itemless &&
          (given.inputs ++ right.inputs).all (fun name => (f.params.find? (·.name.text == name)).isSome) then
        some ⟨none, selected, comparison, right, given⟩
      else none
    | _, _ => none
    else none
  | _, _ => none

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

/-- The inputs that have to stay as they were. -/
def Goal.reads (goal : Goal) : List String := goal.given.inputs ++ goal.right.inputs

private def Goal.isList (goal : Goal) (file : File) (type : String) : Value → Bool
  | .path head parts => (goal.over.any fun (root, own) => head.text == root.text && parts.map Name.text == own.map Name.text) &&
      (choiceOf? file type head.text).isNone
  | _ => false

/-- What the goal's list is in an environment, if it has one. -/
def Goal.Over (goal : Goal) (env : Env) (items : List Result) : Prop :=
  ∀ root parts, goal.over = some (root, parts) → (env.lookup root.text).bind (·.project parts) = some (.list items)

/-- Whether two numbers that meet the first comparison meet the second. -/
private def implies : Comparison → Comparison → Bool
  | .eq, .le | .eq, .ge | .lt, .le | .lt, .ne | .gt, .ge | .gt, .ne => true
  | a, b => decide (a = b)

def sameParts (a b : List Name) : Bool := a.map Name.text == b.map Name.text

/-- Whether a checked comparison puts the selected part of a call's result on the right
side of an argument. -/
private def Goal.fromArgument (goal : Goal) (post : Predicate) : Bool :=
  post.subject.text == "result" && sameParts post.subjectPath goal.selected && post.relationShift == 0 &&
    implies post.comparison (weaken goal.comparison)

/-- Whether a value has the comparison with the call `fn` given `want`: it is that call, a
name in `gained`, or a call whose result compares with an argument that has it. -/
private def callMeets (file : File) (claims : Relations.ClaimCheck) (goal : Goal) (fn : String) (want : List Operand)
    (names : Names) (gained : List String) (ctx : Context) : Nat → List Name → Value → String → Bool
  | 0, _, _, _ => false
  | fuel + 1, selected, value, type =>
    (selected.isEmpty && match value with
      | .path name [] => gained.contains name.text && (choiceOf? file type name.text).isNone
      | _ => false) ||
    match Relations.callParts value with
    | none => false
    | some (key, args) =>
      match file.fnNamed? key with
      | none => false
      | some g =>
        let types := Relations.callTypes g value
        (selected.isEmpty && key == fn && implies .eq goal.comparison && sameArguments file names want types args) ||
          (Relations.callReady file claims ctx.scope ctx.records ctx.assumptions key args g &&
            (Relations.checkedComparisons file claims g).any fun post => (goal.of selected).fromArgument post &&
              match post.parameter with
              | none => false
              | some input => input.text != "result" &&
                match Relations.argumentFor input.text g.params types args with
                | none => false
                | some (arg, type) =>
                  callMeets file claims goal fn want names gained ctx fuel (post.field.toList ++ post.fieldTail) arg type)

/-- Whether a value a turn ends with has the comparison with the turn's own item. -/
private def ends (file : File) (claims : Relations.ClaimCheck) (facts : BindingFacts) (goal : Goal) (item : Name)
    (ty : String) (ctx : Context) (names : Names) (gained : List String) (steps : List Step) (ret : Value) : Bool :=
  match goal.right with
  | .part field => provesBody file facts (goal.against goal.comparison item field) ty ctx ret steps
  | .input .. => false
  | .call fn want => steps.isEmpty && callMeets file claims goal fn want names gained ctx (bodyDepth [] ret) goal.selected ret ty

/-- Whether a value a turn names is itself on the right side of the call. -/
private def gains (file : File) (claims : Relations.ClaimCheck) (goal : Goal) (names : Names) (gained : List String)
    (ctx : Context) (value : Value) (type : String) : Bool :=
  match goal.right with
  | .part _ | .input .. => false
  | .call fn want => callMeets file claims goal fn want names gained ctx (bodyDepth [] value) [] value type

/-- Whether what a turn's steps return has the comparison with the turn's own item, on
every path that `known` does not say the item is left out on. -/
private def meets (file : File) (claims : Relations.ClaimCheck) (facts : BindingFacts) (goal : Goal) (item : Name)
    (ty : String) : Nat → Context → Names → List String → Ways → List Step → Value → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, ctx, names, gained, known, steps, ret =>
    known.refute goal.given ||
    ends file claims facts goal item ty ctx names gained steps ret ||
    match steps, ret with
    | .bind n t v :: rest, ret =>
      n.text != item.text &&
        meets file claims facts goal item ty fuel (ctx.bind file facts n t v) (names.bind file n.text t.text v)
          ((if gains file claims goal names gained ctx v t.text then [n.text] else []) ++ gained.filter (· != n.text)) known rest ret
    | [], .ifValue op left right operandType yes no _ =>
      meets file claims facts goal item ty fuel (ctx.refine file operandType op.op true left right) names gained
          ((branchWays file names 64 op.op operandType left right true).both known) (yes.steps.getD []) yes.result &&
        meets file claims facts goal item ty fuel (ctx.refine file operandType op.op false left right) names gained
          ((branchWays file names 64 op.op operandType left right false).both known) (no.steps.getD []) no.result
    | [], .matchValue subject [] arms _ =>
      arms.all fun arm => meets file claims facts goal item ty fuel ctx names gained (Ways.both [armFact names subject.text arm.tag.text] known)
        (arm.steps.getD []) arm.result
    | _, _ => false

/-- What a turn can read of its item, and of the inputs the condition reads. -/
private def Goal.names (goal : Goal) (item acc : Name) : Names :=
  (item.text, .item []) :: (goal.reads.filter fun name => name != item.text && name != acc.text).map
    fun name => (name, .input name [])

/-- Each input the goal reads, by its own name. -/
def Goal.inputNames (goal : Goal) : Names := goal.reads.map fun name => (name, .input name [])

/-- Whether a path, and a part of it, leads to a part of an input. -/
private def leads (file : File) (type : String) (value : Value) (own : List Name) (root : Name) (parts : List Name) : Bool :=
  match value with
  | .path head before => head.text == root.text && sameParts (before ++ own) parts && (choiceOf? file type head.text).isNone
  | _ => false

/-- Whether a called function guarantees at least as much of every item: `inner` is its
own guarantee, about a list its caller passes. -/
def Goal.fromCallee (goal : Goal) (file : File) (names : Names) (known : Ways) (params : List ParamDecl) (types : List String)
    (args : List Value) (inner : Goal) : Bool :=
  sameParts inner.selected goal.selected &&
    (match inner.right, goal.right with
      | .part a, .part b => sameParts a b
      | .input a own, .input b parts =>
        (Relations.argumentFor a.text params types args).any fun (arg, type) => leads file type arg own b parts
      | .call fn os, .call fn' ws => fn == fn' && passedArguments file names params types args os ws
      | _, _ => false) &&
    implies inner.comparison goal.comparison &&
    (match inner.over with
      | none => goal.over.isNone
      | some (root, own) =>
        match Relations.argumentFor root.text params types args with
        | some (.path head parts, type) => goal.isList file type (.path head (parts ++ own))
        | _ => false) &&
    goal.given.within inner.given known file names params types args

/-- Whether a call is the one on the right side, and equal to it is enough. -/
private def Goal.isCall (goal : Goal) (file : File) (names : Names) (key : String) (types : List String) (args : List Value) : Bool :=
  match goal.right with
  | .part _ | .input .. => false
  | .call fn want => goal.selected.isEmpty && key == fn && implies .eq goal.comparison && sameArguments file names want types args

/-- Whether what is returned compares with the input on the right side. -/
private def Goal.direct (goal : Goal) (file : File) (facts : BindingFacts) (ty : String) (ctx : Context) (ret : Value) : Bool :=
  match goal.right with
  | .input name parts => provesBody file facts (goal.against goal.comparison name parts) ty ctx ret []
  | _ => false

/-- Whether what the steps return has the comparison with every item. `covered` holds
the parts of names that have it, and `known` what the branches say of the inputs: on a path
that rules the condition out, nothing is owed. -/
def covers (file : File) (claims : Relations.ClaimCheck) (facts : BindingFacts) (goal : Goal) (covered : List (Name × List Name))
    (ty : String) : Nat → Context → Names → Ways → List Step → Value → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, ctx, names, known, .bind n t v :: rest, ret =>
    let paths := ([] :: suffixes goal.selected).filter fun path =>
      covers file claims facts (goal.of path) covered t.text fuel ctx names known [] v
    goal.over.all (·.1.text != n.text) && !goal.reads.contains n.text &&
      covers file claims facts goal (paths.map (fun path => (n, path)) ++ covered.filter (·.1.text != n.text)) ty fuel
        (ctx.bind file facts n t v) (names.bind file n.text t.text v) known rest ret
  | fuel + 1, ctx, names, known, [], ret =>
    known.refute goal.given || goal.direct file facts ty ctx ret ||
    (covered.any fun (name, parts) =>
      provesBody file facts (goal.against (weaken goal.comparison) name parts) ty ctx ret []) ||
    match ret with
    | .ifValue op left right operandType yes no _ =>
      covers file claims facts goal covered ty fuel (ctx.refine file operandType op.op true left right) names
          ((branchWays file names 64 op.op operandType left right true).both known) (yes.steps.getD []) yes.result &&
      covers file claims facts goal covered ty fuel (ctx.refine file operandType op.op false left right) names
          ((branchWays file names 64 op.op operandType left right false).both known) (no.steps.getD []) no.result
    | .matchValue subject [] arms _ =>
      arms.all fun arm => covers file claims facts goal covered ty fuel ctx names
        (Ways.both [armFact names subject.text arm.tag.text] known) (arm.steps.getD []) arm.result
    | .forValue item collection collectionType acc initial body _ =>
      let turn := (ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown acc.text ty
      item.text != acc.text &&
      provesBody file facts (goal.against (weaken goal.comparison) acc goal.selected) ty turn body.result (body.steps.getD []) &&
      ((goal.isList file collectionType collection &&
          meets file claims facts goal item ty (bodyDepth (body.steps.getD []) body.result) turn (goal.names item acc) [] known
            (body.steps.getD []) body.result) ||
        covers file claims facts goal covered ty fuel ctx names known [] initial)
    | value =>
      match Relations.callParts value with
      | none => false
      | some (key, args) =>
        match file.fnNamed? key with
        | none => false
        | some g =>
          let types := Relations.callTypes g value
          goal.isCall file names key types args ||
          Relations.callReady file claims ctx.scope ctx.records ctx.assumptions key args g &&
            ((g.claims.any fun c => (goalFor file g c).any fun inner =>
                goal.fromCallee file names known g.params types args inner && claims g c) ||
              (Relations.checkedComparisons file claims g).any fun post => goal.fromArgument post &&
                match post.parameter with
                | none => false
                | some input => input.text != "result" &&
                  match Relations.argumentFor input.text g.params types args with
                  | none => false
                  | some (arg, type) =>
                    covers file claims facts (goal.of (post.field.toList ++ post.fieldTail)) covered type fuel ctx names known [] arg)
  | _, _, _, _, _, _ => false

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    covers file claims (Relations.bindingFacts file claims) goal [] f.result.text (bodyDepth f.steps f.returnValue)
      (RelationalReturns.inputs file f) goal.inputNames [[]] f.steps f.returnValue

/-- The selected part of `r` has the comparison with the right side for `item`. -/
def Goal.Covers (goal : Goal) (file : File) (inputs : Env) (r item : Result) : Prop :=
  ∃ x y, r.project goal.selected = some (.number x) ∧ goal.right.Gives file inputs item y ∧
    Relations.compare goal.comparison x y = true

/-- The part a guarantee compares each item by is a number, and so is an input it compares with. -/
def Goal.Numbers (goal : Goal) (inputs : Env) (items : List Result) : Prop :=
  (∀ v ∈ items, ∀ field, goal.right = .part field → ∃ y, v.project field = some (.number y)) ∧
  ∀ name parts, goal.right = .input name parts → ∃ y, (inputs.lookup name.text).bind (·.project parts) = some (.number y)

/-- What a called function guarantees of every item, or of no list, holds of what a call to it returns.
Its list is one of numbers where the guarantee compares it. -/
def CalleeItems (file : File) (claims : Relations.ClaimCheck) : Prop :=
  ∀ {scope records assumptions key args g env types rs r c goal items},
    GuardModels (records : RecordScope).guards env → file.fnNamed? key = some g →
    Relations.callReady file claims scope records assumptions key args g = true →
    SourceEvaluatesArgs file true env args types rs →
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
    c ∈ g.claims → claims g c = true → goalFor file g c = some goal →
    goal.Over (bindParams g.params rs) items →
    goal.Numbers (bindParams g.params rs) items →
    ∀ v ∈ items, goal.given.value file (bindParams g.params rs) v = true → goal.Covers file (bindParams g.params rs) r v

private theorem implies_sound {a b : Comparison} {x y : Int} (ruled : implies a b = true)
    (holds : Relations.compare a x y = true) : Relations.compare b x y = true := by
  cases a <;> cases b <;> simp [implies, Relations.compare, RelationalGuards.compare] at * <;> omega

theorem sameParts_project {a b : List Name} (same : sameParts a b = true) (r : Result) : r.project a = r.project b :=
  projectNames (by simpa [sameParts] using same)

private theorem weaken_sound {comparison : Comparison} {x y z : Int}
    (first : Relations.compare (weaken comparison) x y = true) (second : Relations.compare comparison y z = true) :
    Relations.compare comparison x z = true := by
  cases comparison <;> simp [weaken, Relations.compare, RelationalGuards.compare] at * <;> omega

/-- A turn over the list gains its own item and loses none, so the fold ends with all. -/
theorem folded {file : File} {env : Env} {item acc type : String} {body : ConditionalBranch Value}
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

/-- A call's result is on the right side of an argument that has the comparison. -/
private theorem fromArgument_sound {file : File} {inputs : Env} {goal : Goal} {post : Predicate} {input : Name} {values : Env} {r a v : Result}
    (ok : goal.fromArgument post = true) (named : post.parameter = some input) (known : values.lookup input.text = some a)
    (notResult : input.text ≠ "result") (holds : Relations.holds (("result", r) :: values) post = true)
    (has : (goal.of (post.field.toList ++ post.fieldTail)).Covers file inputs a v) :
    goal.Covers file inputs r v := by
  simp only [Goal.fromArgument, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨subject, selected⟩, shift⟩, comparison⟩ := ok
  obtain ⟨y, z, part, itemPart, compared⟩ := has
  simp only [Goal.of] at part itemPart compared
  simp only [Relations.holds, named, subject, List.lookup_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr notResult, known,
    part, Option.bind_eq_bind, Option.bind_some, shift, Int.add_zero] at holds
  cases result : r.project post.subjectPath with
  | none => simp [result] at holds
  | some q =>
    cases q <;> simp [result] at holds
    rename_i x
    exact ⟨x, z, by rwa [← sameParts_project selected], itemPart, weaken_sound (implies_sound comparison holds) compared⟩

/-- Each of the names holds a value on the right side of the call. -/
private def Gained (file : File) (goal : Goal) (inputs env : Env) (v : Result) (gained : List String) : Prop :=
  ∀ name ∈ gained, ∃ q, env.lookup name = some q ∧ (goal.of []).Covers file inputs q v

private theorem callMeets_sound {file : File} {claims : Relations.ClaimCheck}
    (comparisons : Relations.CalleeComparisons file claims) {inputs env : Env} {v : Result} {goal : Goal} {fn : String}
    {want : List Operand} (side : goal.right = .call fn want) {names : Names} (held : names.Hold file inputs env v)
    {gained : List String} (has : Gained file goal inputs env v gained) {ctx : Context} (models : ctx.Models env) :
    ∀ fuel {selected : List Name} {value : Value} {type : String} {r : Result}, SourceEvaluates file true env value type r →
      callMeets file claims goal fn want names gained ctx fuel selected value type = true →
      (∀ {g rs r}, file.fnNamed? fn = some g → SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
        AllGive file inputs v want rs → ∃ y, r = .number y) →
      (goal.of selected).Covers file inputs r v
  | 0, _, _, _, _, _, ok, _ => by simp [callMeets] at ok
  | fuel + 1, selected, value, type, r, ev, ok, numeric => by
    simp only [callMeets, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at ok
    rcases ok with ⟨rfl, ok⟩ | ok
    · split at ok <;> try contradiction
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
      obtain ⟨q, lookup, covers⟩ := has _ ok.1
      cases ev with
      | tagAlone isTag => rw [ok.2] at isTag; contradiction
      | param _ actual projected _ =>
        rw [lookup] at actual; cases actual
        simp only [Result.project, Option.some.injEq] at projected
        exact projected ▸ covers
      | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
    · split at ok <;> try contradiction
      rename_i key args call
      split at ok <;> try contradiction
      rename_i g named
      obtain ⟨rs, evaluated, body⟩ := Relations.call_runs call named ev
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.any_eq_true] at ok
      rcases ok with ⟨⟨⟨rfl, rfl⟩, equal⟩, same⟩ | ⟨ready, post, member, matched, ok⟩
      · have given := EachCondition.sameArguments_sound held evaluated same
        obtain ⟨y, rfl⟩ := numeric named body given
        exact ⟨y, y, rfl, by simp only [Goal.of, side]; exact ⟨g, rs, named, given, body⟩,
          implies_sound equal (by simp [Relations.compare, RelationalGuards.compare])⟩
      · split at ok <;> try contradiction
        rename_i input parameter
        simp only [Bool.and_eq_true, bne_iff_ne] at ok
        obtain ⟨notResult, ok⟩ := ok
        split at ok <;> try contradiction
        rename_i arg argType found
        obtain ⟨a, lookup, argRun⟩ := Relations.argumentFor_sound evaluated found
        have subject : post.subject.text = "result" := by
          simp only [Goal.fromArgument, Bool.and_eq_true, beq_iff_eq] at matched
          exact matched.1.1.1
        have holds := Relations.callReady_comparisons comparisons models.guards named ready evaluated body post member subject
        exact fromArgument_sound matched parameter lookup notResult holds
          (callMeets_sound comparisons side held has models fuel argRun ok numeric)

/-- A call on the right side gives a number whenever it returns. -/
private def Goal.Numeric (goal : Goal) (file : File) (inputs : Env) (v : Result) : Prop :=
  ∀ fn want, goal.right = .call fn want → ∀ {g rs r}, file.fnNamed? fn = some g →
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
    AllGive file inputs v want rs → ∃ y, r = .number y

private theorem meets_sound {file : File} {claims : Relations.ClaimCheck} {facts : BindingFacts}
    (helpers : BindingModels file facts) (comparisons : Relations.CalleeComparisons file claims)
    {inputs : Env} {v : Result} {goal : Goal} {item : Name} {ty : String}
    (number : ∀ field, goal.right = .part field → ∃ y, v.project field = some (.number y))
    (numeric : goal.Numeric file inputs v) (owed : goal.given.value file inputs v = true) :
    ∀ fuel {ctx : Context} {env : Env} {names : Names} {gained known steps ret r}, ctx.Models env → names.Hold file inputs env v →
      Gained file goal inputs env v gained → known.Hold file inputs v → env.lookup item.text = some v →
      meets file claims facts goal item ty fuel ctx names gained known steps ret = true →
      SourceEvaluatesBody file true env steps ret ty r → goal.Covers file inputs r v
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [meets] at ok
  | fuel + 1, ctx, env, names, gained, known, steps, ret, r, models, held, has, said, found, ok, run => by
    unfold meets at ok
    simp only [Bool.or_eq_true] at ok
    rcases ok with (left | proved) | ok
    · rw [Ways.refute_sound left said] at owed
      contradiction
    · unfold ends at proved
      split at proved
      · rename_i field side
        obtain ⟨y, part⟩ := number field side
        obtain ⟨x, result, compared⟩ := against_sound helpers models found part proved run
        exact ⟨x, y, result, by rw [side]; exact part, compared⟩
      · contradiction
      · rename_i fn want side
        simp only [Bool.and_eq_true, List.isEmpty_iff] at proved
        obtain ⟨rfl, proved⟩ := proved
        cases run with
        | ret ev => exact callMeets_sound comparisons side held has models _ ev proved (numeric fn want side)
    · split at ok
      · simp only [Bool.and_eq_true, bne_iff_ne] at ok
        cases run with
        | bind evaluated body =>
          rename_i a
          refine meets_sound helpers comparisons number numeric owed fuel (models.bind helpers evaluated) (held.bind evaluated)
            ?_ said
            (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm ok.1)] using found) ok.2 body
          intro name member
          rcases List.mem_append.mp member with added | old
          · split at added
            · rename_i proved
              cases List.mem_singleton.mp added
              refine ⟨a, by simp, ?_⟩
              unfold gains at proved
              split at proved
              · contradiction
              · contradiction
              · rename_i fn want side
                exact callMeets_sound comparisons side held has models _ evaluated proved (numeric fn want side)
            · cases added
          · obtain ⟨old, other⟩ := List.mem_filter.mp old
            obtain ⟨q, lookup, covers⟩ := has name old
            exact ⟨q, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp other)] using lookup, covers⟩
      · simp only [Bool.and_eq_true] at ok
        cases run with
        | ret ev =>
          cases ev with
          | ifValue _ first second body =>
            dsimp only at body
            split at body
            · rename_i taken
              exact meets_sound helpers comparisons number numeric owed fuel (models.refine first second taken) held has
                ((branchWays_sound held _ first second taken).both said) found ok.1 body
            · rename_i skipped
              have skipped := Bool.eq_false_iff.mpr skipped
              exact meets_sound helpers comparisons number numeric owed fuel (models.refine first second skipped) held has
                ((branchWays_sound held _ first second skipped).both said) found ok.2 body
      · cases run with
        | ret ev =>
          cases ev with
          | matchLocal _ subject chosen branch =>
            have tag := List.find?_some chosen
            simp only [beq_iff_eq] at tag
            exact meets_sound helpers comparisons number numeric owed fuel models held has (Ways.Hold.both ⟨_, List.mem_singleton_self _, armFact_sound held (tag ▸ subject)⟩ said) found
              (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some chosen)) branch
          | matchGlobal _ missing _ _ chosen branch =>
            refine meets_sound helpers comparisons number numeric owed fuel models held has (Ways.Hold.both ⟨_, List.mem_singleton_self _, ?_⟩ said) found
              (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some chosen)) branch
            exact EachCondition.armFact_unread held missing
      · contradiction

/-- A path to the goal's list, evaluated up to any point of it. -/
private theorem isList_read {file : File} {goal : Goal} {env : Env} {items : List Result} {head : Name}
    {parts suffix : List Name} {type : String} {q : Result}
    (over : goal.isList file type (.path head (parts ++ suffix)) = true)
    (list : goal.Over env items)
    (ev : SourceEvaluates file true env (.path head parts) type q) : q.project suffix = some (.list items) := by
  simp only [Goal.isList, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at over
  obtain ⟨⟨⟨root, own⟩, is, sameRoot, sameParts⟩, noChoice⟩ := over
  have list := list root own is
  have read : (RelationalGuards.Path.mk head.text ((parts ++ suffix).map Name.text)).read env = some (.list items) := by
    cases bound : env.lookup root.text with
    | none => simp [bound] at list
    | some base =>
      simp only [bound, Option.bind_some] at list
      simp only [RelationalGuards.Path.read, sameRoot, bound, Option.bind_some]
      exact (projectNames (b := own)
        (by simp only [RelationalGuards.Path.names, Function.comp_def, List.map_map, sameParts, List.map_id'])).trans list
  exact RelationalGuards.read_evaluated_path noChoice read ev

private def Covered (file : File) (goal : Goal) (inputs env : Env) (items : List Result) (covered : List (Name × List Name)) : Prop :=
  ∀ name parts, (name, parts) ∈ covered → ∃ q, env.lookup name.text = some q ∧
    ∀ v ∈ items, goal.given.value file inputs v = true → (goal.of parts).Covers file inputs q v

/-- The inputs a condition reads are what they were when the function started. -/
def Unchanged (names : List String) (inputs env : Env) : Prop :=
  ∀ name ∈ names, ∃ q, env.lookup name = some q ∧ inputs.lookup name = some q

theorem Goal.inputNames_hold {file : File} {goal : Goal} {inputs env : Env} (nsd : NoStoredDefinedOps file) (same : Unchanged goal.reads inputs env) (v : Result) :
    goal.inputNames.Hold file inputs env v := by
  refine ⟨nsd, fun name operand member => ?_⟩
  obtain ⟨other, read, eq⟩ := List.mem_map.mp member
  cases eq
  obtain ⟨q, seen, original⟩ := same name read
  exact ⟨q, seen, by simp [EachCondition.Operand.result, EachCondition.named, Result.project, original]⟩

private theorem leads_read {file : File} {env : Env} {type : String} {value : Value} {own parts : List Name} {root : Name} {q r : Result}
    (leading : leads file type value own root parts = true) (known : (env.lookup root.text).bind (·.project parts) = some r)
    (ev : SourceEvaluates file true env value type q) : q.project own = some r := by
  unfold leads at leading
  split at leading <;> try contradiction
  rename_i head before
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at leading
  obtain ⟨⟨sameRoot, same⟩, noChoice⟩ := leading
  have read : (RelationalGuards.Path.mk head.text ((before ++ own).map Name.text)).read env = some r := by
    cases bound : env.lookup root.text with
    | none => simp [bound] at known
    | some base =>
      simp only [bound, Option.bind_some] at known
      simp only [RelationalGuards.Path.read, sameRoot, bound, Option.bind_some]
      exact (projectNames (b := before ++ own) (by simp [RelationalGuards.Path.names, Function.comp_def])).trans
        ((sameParts_project same base).trans known)
  exact RelationalGuards.read_evaluated_path noChoice read ev

/-- The comparison a called function guarantees, read for the caller's items. -/
theorem fromCallee_sound {file : File} {goal inner : Goal} {env inputs : Env} {items : List Result}
    {params : List ParamDecl} {types : List String} {args : List Value} {rs : List Result} {r : Result}
    {names : Names} {known : Ways} (held : ∀ v ∈ items, names.Hold file inputs env v) (said : ∀ v ∈ items, known.Hold file inputs v)
    (ok : goal.fromCallee file names known params types args inner = true)
    (list : goal.Over env items)
    (numbers : goal.Numbers inputs items) (same : Unchanged goal.reads inputs env)
    (evaluated : SourceEvaluatesArgs file true env args types rs)
    (contract : inner.Over (bindParams params rs) items →
      inner.Numbers (bindParams params rs) items →
      ∀ v ∈ items, inner.given.value file (bindParams params rs) v = true → inner.Covers file (bindParams params rs) r v) :
    ∀ v ∈ items, goal.given.value file inputs v = true → goal.Covers file inputs r v := by
  simp only [Goal.fromCallee, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨selected, field⟩, comparison⟩, passed⟩, given⟩ := ok
  have theirList : inner.Over (bindParams params rs) items := by
    intro root own is
    rw [is] at passed
    dsimp only at passed
    split at passed <;> try contradiction
    rename_i head parts type found
    obtain ⟨a, lookup, ev⟩ := Relations.argumentFor_sound evaluated found
    simpa [lookup] using isList_read passed list ev
  split at field <;> try contradiction
  · rename_i theirField ourField innerSide goalSide
    have theirs := contract theirList ⟨fun v member part side => by
      rw [innerSide] at side
      cases side
      simpa only [sameParts_project field] using numbers.1 v member _ goalSide, fun _ _ side => by simp [innerSide] at side⟩
    intro v member owed
    obtain ⟨x, y, part, itemPart, compared⟩ := theirs v member (EachCondition.Cond.within_sound (held v member) evaluated (said v member) given owed)
    exact ⟨x, y, by rwa [← sameParts_project selected], by
      rw [innerSide] at itemPart
      rw [goalSide]
      exact (sameParts_project field v).symm.trans itemPart, implies_sound comparison compared⟩
  · rename_i a own b parts innerSide goalSide
    obtain ⟨⟨arg, type⟩, found, leading⟩ := (Option.any_eq_true ..).mp field
    obtain ⟨q, lookup, ev⟩ := Relations.argumentFor_sound evaluated found
    obtain ⟨y, number⟩ := numbers.2 b parts goalSide
    obtain ⟨base, seen, original⟩ := same b.text (by simp [Goal.reads, goalSide, Right.inputs])
    have theirNumber : ((bindParams params rs).lookup a.text).bind (·.project own) = some (.number y) := by
      rw [lookup]
      exact leads_read leading ((congrArg (·.bind (·.project parts)) (seen.trans original.symm)).trans number) ev
    have theirs := contract theirList ⟨fun _ _ _ side => by simp [innerSide] at side, fun _ _ side => by
      rw [innerSide] at side
      cases side
      exact ⟨y, theirNumber⟩⟩
    intro v member owed
    obtain ⟨x, z, part, gives, compared⟩ := theirs v member (EachCondition.Cond.within_sound (held v member) evaluated (said v member) given owed)
    rw [innerSide] at gives
    simp only [Right.Gives, theirNumber, Option.some.injEq, Result.number.injEq] at gives
    subst gives
    exact ⟨x, y, by rwa [← sameParts_project selected], by rw [goalSide]; exact number, implies_sound comparison compared⟩
  · rename_i fn os fn' ws innerSide goalSide
    simp only [Bool.and_eq_true, beq_iff_eq] at field
    obtain ⟨rfl, field⟩ := field
    have theirs := contract theirList ⟨fun v member part side => by simp [innerSide] at side, fun _ _ side => by simp [innerSide] at side⟩
    intro v member owed
    obtain ⟨x, y, part, gives, compared⟩ := theirs v member (EachCondition.Cond.within_sound (held v member) evaluated (said v member) given owed)
    rw [innerSide] at gives
    obtain ⟨g, rs', named, given', body⟩ := gives
    exact ⟨x, y, by rwa [← sameParts_project selected], by
      rw [goalSide]
      exact ⟨g, rs', named, EachCondition.passedArguments_gives (held v member) evaluated field given', body⟩,
      implies_sound comparison compared⟩

theorem covers_sound {file : File} {claims : Relations.ClaimCheck} {facts : BindingFacts}
    (nsd : NoStoredDefinedOps file) (helpers : BindingModels file facts) (comparisons : Relations.CalleeComparisons file claims)
    (callees : CalleeItems file claims)
    {items : List Result} {inputs : Env} : ∀ fuel {goal : Goal} {covered ty ctx env names known steps ret r}, (ctx : Context).Models env →
      goal.Over env items →
      goal.Numbers inputs items → (∀ v ∈ items, goal.Numeric file inputs v) → Unchanged goal.reads inputs env →
      Covered file goal inputs env items covered →
      (∀ v ∈ items, (names : Names).Hold file inputs env v) → (∀ v ∈ items, (known : Ways).Hold file inputs v) →
      covers file claims facts goal covered ty fuel ctx names known steps ret = true →
      SourceEvaluatesBody file true env steps ret ty r →
        ∀ v ∈ items, goal.given.value file inputs v = true → goal.Covers file inputs r v
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [covers] at ok
  | fuel + 1, goal, covered, ty, ctx, env, names, known, steps, ret, r, models, list, numbers, numeric, same, held, called, said, ok, run => by
    cases steps with
    | cons step rest =>
      cases step <;> simp only [covers, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok <;> try contradiction
      rename_i n t value
      cases run with
      | bind evaluated body =>
        rename_i a
        refine covers_sound nsd helpers comparisons callees fuel (models.bind helpers evaluated) ?_ numbers numeric ?_ ?_
          (fun v member => (called v member).bind evaluated) said ok.2 body
        · intro root own is
          have apart : root.text ≠ n.text := by simpa [is] using ok.1.1
          simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using list root own is
        · intro name member
          obtain ⟨q, lookup, original⟩ := same name member
          have other : name ≠ n.text := fun e => ok.1.2 (e ▸ member)
          exact ⟨q, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr other] using lookup, original⟩
        · intro name parts member
          rcases List.mem_append.mp member with added | old
          · obtain ⟨path, proved, eq⟩ := List.mem_map.mp added
            cases eq
            exact ⟨a, by simp, covers_sound nsd helpers comparisons callees fuel (goal := goal.of parts) models list numbers numeric same held called said
              (List.mem_filter.mp proved).2 (.ret evaluated)⟩
          · obtain ⟨old, other⟩ := List.mem_filter.mp old
            obtain ⟨q, found, has⟩ := held name parts old
            exact ⟨q, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp other)] using found, has⟩
    | nil =>
      simp only [covers, Bool.or_eq_true, List.any_eq_true] at ok
      rcases ok with ((ruled | direct) | ⟨⟨name, parts⟩, member, proved⟩) | ok
      · intro v member owed
        rw [Ways.refute_sound ruled (said v member)] at owed
        contradiction
      · intro v _ _
        unfold Goal.direct at direct
        split at direct <;> try contradiction
        rename_i name parts side
        obtain ⟨y, number⟩ := numbers.2 name parts side
        obtain ⟨base, seen, original⟩ := same name.text (by simp [Goal.reads, side, Right.inputs])
        obtain ⟨x, result, compared⟩ := against_sound helpers models seen (by simpa [original] using number) direct run
        exact ⟨x, y, result, by rw [side]; exact number, compared⟩
      · obtain ⟨q, found, has⟩ := held name parts member
        intro v present owed
        obtain ⟨y, z, part, itemPart, known⟩ := has v present owed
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
                exact covers_sound nsd helpers comparisons callees fuel (models.refine first second taken) list numbers numeric same held called
                  (fun v member => (branchWays_sound (called v member) _ first second taken).both (said v member)) ok.1 body
              · rename_i skipped
                exact covers_sound nsd helpers comparisons callees fuel (models.refine first second (by simpa using skipped)) list numbers numeric
                  same held called (fun v member => (branchWays_sound (called v member) _ first second
                    (by simpa using skipped)).both (said v member)) ok.2 body
          · cases ev with
            | matchLocal _ subject found branch =>
              have tag := List.find?_some found
              simp only [beq_iff_eq] at tag
              exact covers_sound nsd helpers comparisons callees fuel models list numbers numeric same held called
                (fun v member => Ways.Hold.both ⟨_, List.mem_singleton_self _, armFact_sound (called v member) (tag ▸ subject)⟩ (said v member))
                (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
            | matchGlobal _ missing _ _ found branch =>
              exact covers_sound nsd helpers comparisons callees fuel models list numbers numeric same held called
                (fun v member => Ways.Hold.both
                  ⟨_, List.mem_singleton_self _, EachCondition.armFact_unread (called v member) missing⟩ (said v member))
                (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
          · rename_i item collection collectionType acc initial body _
            simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at ok
            obtain ⟨⟨different, keeps⟩, ok⟩ := ok
            have turnModels : ∀ value state, ((ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown
                acc.text ty).Models ((acc.text, state) :: (item.text, value) :: env) :=
              fun _ _ => models.bindUnknown.bindUnknown
            have kept : ∀ {value state next}, SourceEvaluatesBody file true ((acc.text, state) :: (item.text, value) :: env)
                (body.steps.getD []) body.result ty next → ∀ v, goal.Covers file inputs state v → goal.Covers file inputs next v := by
              intro value state next turn v known
              obtain ⟨y, z, part, itemPart, known⟩ := known
              obtain ⟨x, result, compared⟩ := against_sound helpers (turnModels value state) (by simp) part keeps turn
              exact ⟨x, z, result, itemPart, weaken_sound compared known⟩
            cases ev with
            | forValue _ evaluated cursor first fold =>
              rcases ok with ⟨over, gains⟩ | starts
              · cases collection <;> simp only [Goal.isList] at over <;> try contradiction
                have values := isList_read (suffix := []) (by simpa [Goal.isList] using over) list evaluated
                simp only [Result.project, Option.some.injEq] at values
                subst values
                simp only [ForCursor.ofResult, Option.some.injEq] at cursor
                subst cursor
                refine (folded (has := fun r v => goal.given.value file inputs v = true → goal.Covers file inputs r v) ?_ (fun _ member => member) fold).1
                intro value state next member turn
                refine ⟨fun owed => ?_, fun v _ known owed => kept turn v (known owed)⟩
                have names : (goal.names item acc).Hold file inputs ((acc.text, state) :: (item.text, value) :: env) value := by
                  refine ⟨nsd, fun name operand member => ?_⟩
                  rcases List.mem_cons.mp member with eq | member
                  · cases eq
                    exact ⟨value, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different],
                      by simp [EachCondition.Operand.result, EachCondition.named, Result.project]⟩
                  · obtain ⟨other, kept, eq⟩ := List.mem_map.mp member
                    cases eq
                    obtain ⟨member, apart⟩ := List.mem_filter.mp kept
                    simp only [Bool.and_eq_true, bne_iff_ne] at apart
                    obtain ⟨q, lookup, original⟩ := same name member
                    exact ⟨q, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart.1, beq_eq_false_iff_ne.mpr apart.2, lookup],
                      by simp [EachCondition.Operand.result, EachCondition.named, Result.project, original]⟩
                exact meets_sound helpers comparisons (numbers.1 value member) (numeric value member) owed _
                  (turnModels value state) names (by intro _ member; cases member) (said value member)
                  (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different]) gains turn
              · exact fold.keeps (holds := fun q => ∀ v ∈ items, goal.given.value file inputs v = true → goal.Covers file inputs q v)
                  (fun known turn v member owed => kept turn v (known v member owed))
                  (covers_sound nsd helpers comparisons callees fuel models list numbers numeric same held called said starts (.ret first))
          · split at ok <;> try contradiction
            rename_i key args call
            split at ok <;> try contradiction
            rename_i g named
            simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at ok
            obtain ⟨rs, evaluated, body⟩ := Relations.call_runs call named ev
            rcases ok with is | ⟨ready, ok⟩
            · intro v member _
              unfold Goal.isCall at is
              split at is <;> try contradiction
              rename_i fn want side
              simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at is
              obtain ⟨⟨⟨whole, rfl⟩, equal⟩, arguments⟩ := is
              have given := EachCondition.sameArguments_sound (called v member) evaluated arguments
              obtain ⟨y, rfl⟩ := numeric v member _ want side named body given
              exact ⟨y, y, by simp [whole, Result.project], by rw [side]; exact ⟨g, rs, named, given, body⟩,
                implies_sound equal (by simp [Relations.compare, RelationalGuards.compare])⟩
            rcases ok with ⟨c, member, ok⟩ | ⟨post, member, matched, ok⟩
            · cases isGoal : goalFor file g c with
              | none => simp [isGoal] at ok
              | some inner =>
              simp only [isGoal, Option.any_some] at ok
              simp only [Bool.and_eq_true] at ok
              exact fromCallee_sound called said ok.1 list numbers same evaluated
                (callees models.guards named ready evaluated body member ok.2 isGoal)
            · split at ok <;> try contradiction
              rename_i input parameter
              simp only [Bool.and_eq_true, bne_iff_ne] at ok
              obtain ⟨notResult, ok⟩ := ok
              split at ok <;> try contradiction
              rename_i arg type found
              obtain ⟨a, lookup, argRun⟩ := Relations.argumentFor_sound evaluated found
              have subject : post.subject.text = "result" := by
                simp only [Goal.fromArgument, Bool.and_eq_true, beq_iff_eq] at matched
                exact matched.1.1.1
              have holds := Relations.callReady_comparisons comparisons models.guards named ready evaluated body post member subject
              have has := covers_sound nsd helpers comparisons callees fuel
                (goal := goal.of (post.field.toList ++ post.fieldTail)) models list numbers numeric same held called said ok (.ret argRun)
              exact fun v member owed => fromArgument_sound matched parameter lookup notResult holds (has v member owed)

theorem shapeItem {file : File} {type : String} : ∀ {items : List Result}, ShapeItems file items type →
    ∀ v ∈ items, HasShape file v type
  | _, .cons first rest, v, member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact first
    · exact shapeItem rest v member

/-- The list a goal is about is one, of items with its item type's shape. -/
theorem inputItems {file : File} {f : FnDecl} {root : Name} {parts : List Name} {args : List Result}
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    {type : String} (element : itemType file f root parts = some type) :
    ∃ items, ((bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) ∧
      ∀ v ∈ items, HasShape file v type := by
    unfold itemType at element
    simp only [Option.bind_eq_bind, Option.pure_def] at element
    obtain ⟨list, input, element⟩ := Option.bind_eq_some_iff.mp element
    obtain ⟨decl, named, element⟩ := Option.bind_eq_some_iff.mp element
    split at element <;> try contradiction
    rename_i label itemName nonEmpty unordered mapItems body
    simp only [Option.some.injEq] at element
    subst element
    unfold OrderingClaim.inputType at input
    cases found : f.params.find? (·.name.text == root.text) with
    | none => simp [found] at input
    | some param =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at input
      obtain ⟨r, seen, shaped⟩ := shapedParameter shapes found
      obtain ⟨value, projected, listShape⟩ := project_shape file listOK parts r _ _ shaped input
      have isList : ∃ items, value = .list items ∧ ShapeItems file items itemName.text := by
        cases listShape with
        | list named' body' _ _ items => rw [named] at named'; cases named'; simp at body'; exact ⟨_, rfl, body'.1 ▸ items⟩
        | range item _ _ _ => simp [File.rangeItem?, named] at item
        | number named' body' _ | decimal named' body' _ | text named' body' _ | parts named' body' _ | tag named' body' _ _ =>
          rw [named] at named'; cases named'; simp at body'
      obtain ⟨items, rfl, itemShapes⟩ := isList
      exact ⟨items, by simp [seen, projected], shapeItem itemShapes⟩

private theorem argumentCount {file : File} : ∀ {args : List Result} {params : List ParamDecl},
    ShapeArgs file args params → args.length = params.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [argumentCount rest]

/-- A call that a guarantee compares with gives a number, and one in its condition a value of its
type, for each item if it is about a list. Every call of a
program returns; this asks that the evaluator reaches its answer within `claimFuel`. -/
def Answers (file : File) (f : FnDecl) (c : Claim) (args : List Result) (r : Result) : Prop :=
  (∀ condition, c.given = some condition →
    (c.each = none → EachCondition.ConditionAnswers file (("result", r) :: bindParams f.params args) condition) ∧
    ∀ each root parts items, c.each = some ⟨each, .path root parts⟩ →
      ((("result", r) :: bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) →
      ∀ v ∈ items, EachCondition.ConditionAnswers file ((each.text, v) :: ("result", r) :: bindParams f.params args) condition) ∧
  ∀ left comparison fn written, c.holds = .compare left comparison (.call fn written) →
    (c.each = none → ∃ y, claimValue file (("result", r) :: bindParams f.params args) (.call fn written) = some (.int y)) ∧
    ∀ each root parts items, c.each = some ⟨each, .path root parts⟩ →
      ((("result", r) :: bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) →
      ∀ v ∈ items, ∃ y, claimValue file ((each.text, v) :: ("result", r) :: bindParams f.params args) (.call fn written) =
        some (.int y)

/-- The right side of a guarantee is the number its goal says, for an item. -/
theorem rightFor_sound {file : File} {f : FnDecl} {args : List Result} {v : Result} {each type : String} {env : Env}
    {written : Value} {right : Right} (reads : EachCondition.Reads f each args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (known : rightFor file f each type written = some right) (shape : HasShape file v type)
    (answers : ∀ fn xs, written = .call fn xs →
      ∃ y, claimValue file env written = some (.int y)) :
    ∃ y, right.Gives file (bindParams f.params args) v y ∧ claimValue file env written = some (.int y) := by
  unfold rightFor at known
  split at known
  · rename_i item field
    split at known
    · rename_i same
      split at known <;> try contradiction
      rename_i typed
      cases known
      simp only [beq_iff_eq] at same
      cases follow : followParts file type field <;> simp [follow] at typed
      obtain ⟨part, read, partShape⟩ := project_shape file listOK field v _ _ shape follow
      obtain ⟨n, rfl⟩ := integerShape typed partShape
      exact ⟨n, read, by simp [claimValue, same, reads.here, read, ClaimValue.ofResult]⟩
    · rename_i other
      split at known <;> try contradiction
      rename_i eligible
      cases known
      simp only [Bool.and_eq_true, bne_iff_ne] at eligible
      obtain ⟨root, y, found, projected⟩ := OrderingClaim.inputNumber listOK shapes eligible.2
      have seen := (reads.other _ (by simpa using other) eligible.1).trans found
      exact ⟨y, by simp [Right.Gives, found, projected], by simp [claimValue, seen, projected, ClaimValue.ofResult]⟩
  · rename_i fn xs
    split at known <;> try contradiction
    rename_i g named
    split at known <;> try contradiction
    obtain ⟨want, operands, rfl⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨y, answer⟩ := answers fn xs rfl
    refine ⟨y, ?_, answer⟩
    simp only [claimValue, Option.map_eq_some_iff] at answer
    obtain ⟨q, ran, number⟩ := answer
    have q_number : q = .number y := by cases q <;> simp_all [ClaimValue.ofResult]
    subst q_number
    cases evalSourceValue_sound file true _ _ _ _ _ ran with
    | call named' evaluated body =>
      rw [named] at named'
      cases named'
      exact ⟨g, _, named, EachCondition.writtenArguments_sound reads (argumentCount shapes) operands evaluated, body⟩
  · contradiction

theorem Right.Gives.same {file : File} (nsd : NoStoredDefinedOps file) {inputs : Env} {v : Result} {right : Right}
    {a b : Int} (first : right.Gives file inputs v a) (second : right.Gives file inputs v b) : a = b := by
  cases right with
  | part field | input name field => simp only [Right.Gives] at first second; rw [first] at second; simpa using second
  | call fn args =>
    obtain ⟨g, rs, named, given, body⟩ := first
    obtain ⟨g', rs', named', given', body'⟩ := second
    rw [named] at named'
    cases named'
    cases given.same given'
    simpa using body_deterministic nsd body body'

/-- A comparison the result has where its condition holds makes the claim true. -/
theorem claim_holds {file : File} {f : FnDecl} {c : Claim} {args : List Result} {r v : Result} {env : Env}
    {item type : String} {subject : Name} {goal : Goal} {written : Value} {x y : Int}
    (reads : EachCondition.Reads f item args v env) (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file v type)
    (holds : c.holds = .compare (.path subject goal.selected) goal.comparison written)
    (conditions : givenFor file f item type c.given = some goal.given)
    (subjectRead : env.lookup subject.text = some r) (result : r.project goal.selected = some (.number x))
    (gives : goal.right.Gives file (bindParams f.params args) v y) (value : claimValue file env written = some (.int y))
    (answers : ∀ condition, c.given = some condition → EachCondition.ConditionAnswers file env condition)
    (covered : goal.given.value file (bindParams f.params args) v = true → goal.Covers file (bindParams f.params args) r v) :
    expressionTrue file env c = true := by
  have answer : conditionValue file env c.holds = some (Relations.compare goal.comparison x y) := by
    have left : claimValue file env (.path subject goal.selected) = some (.int x) := by
      simp [claimValue, subjectRead, result, ClaimValue.ofResult]
    rw [holds]
    simp only [conditionValue, left, value]
    cases goal.comparison <;> simp [compareClaim, Relations.compare, RelationalGuards.compare]
  have owed : goal.given.value file (bindParams f.params args) v = true → Relations.compare goal.comparison x y = true := by
    intro owed
    obtain ⟨x', y', result', gives', compared⟩ := covered owed
    simp only [result, Option.some.injEq, Result.number.injEq] at result'
    cases Right.Gives.same nsd gives gives'
    exact result' ▸ compared
  cases when : c.given with
  | none =>
    rw [when] at conditions
    have always : goal.given = .always := by simpa [givenFor] using conditions.symm
    simp [expressionTrue, when, answer, owed (by simp [always, Cond.value])]
  | some condition =>
    rw [when] at conditions
    have value := condOf_sound reads listOK nsd shapes shape (answers _ when) conditions
    cases met : goal.given.value file (bindParams f.params args) v with
    | false => simp [expressionTrue, when, value, met, answer]
    | true => simp [expressionTrue, when, value, met, answer, owed met]

theorem resultNumber {file : File} {type : String} {selected : List Name} {r : Result} (listOK : ListOK file)
    (typed : (followParts file type selected).any (intBacked file) = true) (shape : HasShape file r type) :
    ∃ x, r.project selected = some (.number x) := by
  cases follow : followParts file type selected <;> simp [follow] at typed
  obtain ⟨value, projected, valueShape⟩ := project_shape file listOK selected r _ _ shape follow
  obtain ⟨n, rfl⟩ := integerShape typed valueShape
  exact ⟨n, projected⟩

/-- An input on the right side is a number. -/
theorem rightFor_input {file : File} {f : FnDecl} {args : List Result} {each type : String} {written : Value} {right : Right}
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params) (known : rightFor file f each type written = some right) :
    ∀ name parts, right = .input name parts →
      ∃ y, ((bindParams f.params args).lookup name.text).bind (·.project parts) = some (.number y) := by
  rintro name parts rfl
  unfold rightFor at known
  split at known
  · split at known
    · split at known <;> simp at known
    · split at known <;> try contradiction
      rename_i eligible
      cases known
      simp only [Bool.and_eq_true] at eligible
      obtain ⟨root, y, found, projected⟩ := OrderingClaim.inputNumber listOK shapes eligible.2
      exact ⟨y, by simp [found, projected]⟩
  · split at known <;> try contradiction
    split at known <;> simp at known
  · contradiction

/-- What the proof of a goal gives, for each item its right side gives a number for. -/
private theorem goal_covers {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {goal : Goal} {args items : List Result}
    {r : Result} (nsd : NoStoredDefinedOps file) (helpers : BindingModels file (Relations.bindingFacts file claims))
    (comparisons : Relations.CalleeComparisons file claims) (callees : CalleeItems file claims)
    (bound : ∀ name ∈ goal.reads, (f.params.find? (·.name.text == name)).isSome = true)
    (list : goal.Over (bindParams f.params args) items)
    (sides : ∀ v ∈ items, ∃ y, goal.right.Gives file (bindParams f.params args) v y)
    (input : ∀ name parts, goal.right = .input name parts →
      ∃ y, ((bindParams f.params args).lookup name.text).bind (·.project parts) = some (.number y))
    (checked : covers file claims (Relations.bindingFacts file claims) goal [] f.result.text (bodyDepth f.steps f.returnValue)
      (RelationalReturns.inputs file f) goal.inputNames [[]] f.steps f.returnValue = true)
    (shapes : ShapeArgs file args f.params)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∀ v ∈ items, goal.given.value file (bindParams f.params args) v = true → goal.Covers file (bindParams f.params args) r v := by
  have same : Unchanged goal.reads (bindParams f.params args) (bindParams f.params args) := by
    intro name member
    obtain ⟨param, found⟩ := Option.isSome_iff_exists.mp (bound name member)
    obtain ⟨q, seen, _⟩ := shapedParameter shapes found
    exact ⟨q, seen, seen⟩
  refine covers_sound nsd helpers comparisons callees _ models list ?_ ?_ same (by intro _ _ member; cases member)
    (fun v _ => goal.inputNames_hold nsd same v) (fun _ _ => ⟨[], by simp, by simp⟩) checked run
  · refine ⟨fun v member field side => ?_, input⟩
    obtain ⟨y, gives⟩ := sides v member
    exact ⟨y, by simpa [side, Right.Gives] using gives⟩
  · intro v member fn want side g rs q named body given
    obtain ⟨y, gives⟩ := sides v member
    rw [side] at gives
    obtain ⟨g', rs', named', given', body'⟩ := gives
    rw [named] at named'
    cases named'
    cases given.same given'
    exact ⟨y, body_deterministic nsd body body'⟩

/-- A proved guarantee about a list holds for every item. -/
theorem proves_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim} {args : List Result}
    {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (helpers : BindingModels file (Relations.bindingFacts file claims))
    (comparisons : Relations.CalleeComparisons file claims) (callees : CalleeItems file claims)
    (answers : Answers file f c args r) (listed : c.each.isSome = true)
    (checked : proves file claims f c = true) (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ (each root : Name) (parts : List Name) (items : List Result),
      c.each = some ⟨each, .path root parts⟩ ∧ root.text ≠ "result" ∧
      ((bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) ∧
      ∀ v ∈ items, expressionTrue file ((each.text, v) :: ("result", r) :: bindParams f.params args) c = true := by
  unfold proves goalFor at checked
  split at checked
  case h_2 none _ => simp [none] at listed
  case h_3 => simp at checked
  rename_i each root parts subject selected comparison written about holds
  split at checked
  · simp at checked
  rename_i type element
  split at checked
  case h_2 => simp at checked
  rename_i given right conditions sided
  split at checked
  case isFalse => simp at checked
  rename_i eligible
  simp only [Option.any_some] at checked
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at eligible
  obtain ⟨⟨⟨⟨isResult, eachName⟩, rootName⟩, resultTyped⟩, bound⟩ := eligible
  obtain ⟨items, list, itemShape⟩ := inputItems listOK shapes element
  obtain ⟨x, result⟩ := resultNumber listOK resultTyped shape
  have within : ((("result", r) :: bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list items) := by
    simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr rootName] using list
  have sides : ∀ v ∈ items, ∃ y, right.Gives file (bindParams f.params args) v y ∧
      claimValue file ((each.text, v) :: ("result", r) :: bindParams f.params args) written = some (.int y) := by
    intro v member
    refine rightFor_sound (.each f each.text args r v) listOK shapes sided (itemShape v member) ?_
    rintro fn xs rfl
    exact (answers.2 _ _ fn xs holds).2 each root parts items about within v member
  have covered := goal_covers nsd helpers comparisons callees (goal := ⟨some (root, parts), selected, comparison, right, given⟩)
    bound (by rintro _ _ is; cases is; exact list) (fun v member => (sides v member).imp fun _ both => both.1)
    (rightFor_input listOK shapes sided) checked shapes models run
  refine ⟨each, root, parts, items, about, rootName, list, fun v member => ?_⟩
  obtain ⟨y, gives, value⟩ := sides v member
  exact claim_holds (goal := ⟨some (root, parts), selected, comparison, right, given⟩) (.each f each.text args r v) listOK nsd
    shapes (itemShape v member) holds conditions
    (by simp [isResult, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm eachName)]) result gives value
    (fun condition when => (answers.1 condition when).2 each root parts items about within v member) (covered v member)

/-- A proved guarantee that compares the result with a call holds. -/
theorem proves_call_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim} {args : List Result}
    {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (helpers : BindingModels file (Relations.bindingFacts file claims))
    (comparisons : Relations.CalleeComparisons file claims) (callees : CalleeItems file claims)
    (answers : Answers file f c args r) (single : c.each = none)
    (checked : proves file claims f c = true) (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  unfold proves goalFor at checked
  split at checked
  case h_1 some _ => simp [single] at some
  case h_3 => simp at checked
  rename_i subject selected comparison written _ holds
  split at checked
  case isFalse => simp at checked
  split at checked
  case h_2 => simp at checked
  rename_i given right conditions sided
  split at checked
  case isFalse => simp at checked
  rename_i eligible
  simp only [Option.any_some] at checked
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at eligible
  obtain ⟨⟨⟨isResult, resultTyped⟩, _⟩, bound⟩ := eligible
  obtain ⟨x, result⟩ := resultNumber listOK resultTyped shape
  obtain ⟨y, gives, value⟩ := rightFor_sound (.whole f args r) listOK shapes sided shape
    (by rintro fn xs rfl; exact (answers.2 _ _ fn xs holds).1 single)
  have covered := goal_covers nsd helpers comparisons callees (items := [r]) (goal := ⟨none, selected, comparison, right, given⟩)
    bound (by rintro _ _ is; cases is) (fun v member => by cases List.mem_singleton.mp member; exact ⟨y, gives⟩)
    (rightFor_input listOK shapes sided) checked shapes models run r (List.mem_singleton_self r)
  exact claim_holds (goal := ⟨none, selected, comparison, right, given⟩) (.whole f args r) listOK nsd shapes shape holds conditions
    (by simp [isResult]) result gives value (fun condition when => (answers.1 condition when).1 single) covered

end Buttermilk.Verification.EveryItem
