import Buttermilk.KeyedPresence

/-! The source audit for cross-list key disjointness. Each row from the right
list is checked against the left list, and any hit makes the verdict fail. -/

namespace Buttermilk.KeyedDisjointAudit

open Verification (projectNames)
open CompatibilityScan (namedTag namedTag_sound list_no_choice callTwo)

structure Plan where
  left : ParamDecl
  right : ParamDecl
  lookupFn : FnDecl
  lookupPlan : KeyedPresence.Plan
  rightField : Name
  safe : String
  shared : String

def leftKey (p : Plan) (r : Result) : Option Result := r.project [p.lookupPlan.field]

def rightKey (p : Plan) (r : Result) : Option Result := r.project [p.rightField]

private def clash (p : Plan) (left : List Result) (row : Result) : Bool :=
  (rightKey p row).any fun key => left.any (KeyedErasure.keyMatches p.lookupPlan.field key)

private def turnChecks (file : File) (type : String) (item acc : Name) (p : Plan)
    (body : ConditionalBranch Value) : Bool :=
  match body.steps.getD [], body.result with
  | [.bind decision decisionType (.call lookup [.path rows [], .path row [field]])],
    .matchValue subject [] [miss, hit] _ =>
    match miss.result, hit.result with
    | .path keep [], .path conflict [] =>
      lookup.text == p.lookupFn.name.text && decisionType.text == p.lookupFn.result.text &&
      rows.text == p.left.name.text && row.text == item.text && field.text == p.rightField.text &&
      subject.text == decision.text && decision.text != acc.text &&
      miss.tag.text == p.lookupPlan.miss && hit.tag.text == p.lookupPlan.hit &&
      (miss.steps.getD []).isEmpty && (hit.steps.getD []).isEmpty &&
      keep.text == acc.text && conflict.text == p.shared &&
      (choiceOf? file type acc.text).isNone && namedTag file type p.shared
    | _, _ => false
  | _, _ => false

def checks (file : File) (f : FnDecl) (p : Plan) : Bool :=
  match f.params, f.steps, f.returnValue with
  | [left, right], [], .forValue item (.path rows []) listType acc (.path initial []) body _ =>
    left.name.text == p.left.name.text && left.type.text == p.left.type.text &&
    right.name.text == p.right.name.text && right.type.text == p.right.type.text &&
    left.name.text != right.name.text &&
    rows.text == right.name.text && listType == right.type.text && (file.listItem? listType).isSome &&
    initial.text == p.safe && namedTag file f.result.text p.safe && p.safe != p.shared &&
    item.text != left.name.text && acc.text != left.name.text && item.text != acc.text &&
    turnChecks file f.result.text item acc p body
  | _, _, _ => false

private theorem turn_sound {file : File} {type : String} {item acc : Name} {p : Plan}
    {body : ConditionalBranch Value} {env : List (String × Result)}
    {row state r : Result} {left : List Result}
    (nsd : NoStoredDefinedOps file)
    (named : file.fnNamed? p.lookupFn.name.text = some p.lookupFn)
    (lookup : KeyedPresence.checks file p.lookupFn p.lookupPlan = true)
    (inputs : ∃ lt kt, p.lookupFn.params = [⟨p.lookupPlan.input, lt⟩, ⟨p.lookupPlan.needle, kt⟩] ∧ lt.text = p.left.type.text)
    (lookupList : (file.listItem? p.left.type.text).isSome)
    (apart : p.lookupPlan.input.text ≠ p.lookupPlan.needle.text)
    (leftBound : env.lookup p.left.name.text = some (.list left))
    (rowBound : env.lookup item.text = some row) (accBound : env.lookup acc.text = some state)
    (hitMiss : p.lookupPlan.hit ≠ p.lookupPlan.miss)
    (checked : turnChecks file type item acc p body = true)
    (run : SourceEvaluatesBody file true env (body.steps.getD []) body.result type r) :
    r = (if clash p left row then .tag p.shared [] else state) := by
  unfold turnChecks at checked
  split at checked
  next decision decisionType callee rows rowName field subject miss hit pos steps ret =>
    split at checked
    next keep conflict missValue hitValue =>
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, List.isEmpty_iff,
        Option.isNone_iff_eq_none] at checked
      obtain ⟨fnEq, _, rowsEq, rowEq, fieldEq, subjectEq, decisionApart, missTag, hitTag,
        missSteps, hitSteps, keepEq, conflictEq, plain, sharedTag⟩ := checked
      rw [steps, ret] at run
      cases run with
      | bind decided rest =>
        obtain ⟨xs, key, tx, tk, types, lhs, rhs, called⟩ := callTwo (fnEq.symm ▸ named) decided
        obtain ⟨lt, kt, params, listType⟩ := inputs
        have txEq : tx = p.left.type.text := by simp [params] at types; exact types.1.symm.trans listType
        obtain ⟨elem, listed⟩ := Option.isSome_iff_exists.mp lookupList
        have leftValue := KeyedUniqueness.boundPath (txEq ▸ list_no_choice listed _) (rowsEq.symm ▸ leftBound) lhs
        have projected : row.project [field] = some key := by
          cases rhs with
          | param _ read projected _ => rw [rowEq, rowBound] at read; cases read; exact projected
          | value _ missing _ _ _ _ => rw [rowEq, rowBound] at missing; contradiction
        rw [projectNames (b := [p.rightField]) (by simp [fieldEq])] at projected
        rw [leftValue] at called
        have decisionEq := KeyedPresence.checks_sound (rows := left) (needle := key) nsd lookup
          (by simp [params, bindParams])
          (by simp [params, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm apart)]) called
        simp only [clash, rightKey, projected, Option.any_some]
        cases stateEq : left.any (KeyedErasure.keyMatches p.lookupPlan.field key)
        · simp only [stateEq, Bool.false_eq_true, ↓reduceIte] at decisionEq ⊢
          rw [decisionEq] at rest
          have onMiss : SourceEvaluatesBody file true
              ((decision.text, .tag p.lookupPlan.miss []) :: env) (miss.steps.getD []) miss.result type r := by
            cases rest with
            | ret ev =>
              cases ev with
              | matchLocal _ read arm branch =>
                simp only [subjectEq, List.lookup_cons, beq_self_eq_true, Option.some.injEq, Result.tag.injEq] at read
                obtain ⟨tag, rfl⟩ := read
                rw [← tag] at arm
                simp [missTag] at arm
                cases arm
                exact branch
              | matchGlobal _ read _ _ _ _ => simp [subjectEq] at read
          rw [missSteps, missValue] at onMiss
          cases onMiss with
          | ret ev =>
            exact KeyedUniqueness.boundPath (keepEq.symm ▸ plain)
              (by simp [List.lookup_cons, keepEq, beq_eq_false_iff_ne.mpr (Ne.symm decisionApart), accBound]) ev
        · simp only [stateEq, ite_true] at decisionEq ⊢
          rw [decisionEq] at rest
          have onHit : SourceEvaluatesBody file true
              ((decision.text, .tag p.lookupPlan.hit []) :: env) (hit.steps.getD []) hit.result type r := by
            cases rest with
            | ret ev =>
              cases ev with
              | matchLocal _ read arm branch =>
                simp only [subjectEq, List.lookup_cons, beq_self_eq_true, Option.some.injEq, Result.tag.injEq] at read
                obtain ⟨tag, rfl⟩ := read
                rw [← tag] at arm
                simp [missTag, hitTag, beq_eq_false_iff_ne.mpr (Ne.symm hitMiss)] at arm
                cases arm
                exact branch
              | matchGlobal _ read _ _ _ _ => simp [subjectEq] at read
          rw [hitSteps, hitValue] at onHit
          obtain ⟨decl, declared⟩ := namedTag_sound sharedTag
          cases onHit with
          | ret ev =>
            have tag : SourceEvaluates file true ((decision.text, .tag p.lookupPlan.hit []) :: env)
                (.path conflict []) type (.tag conflict.text []) :=
              .tagAlone (conflictEq.symm ▸ declared)
            simpa [conflictEq] using evaluates_deterministic nsd ev tag
    next => contradiction
  next => contradiction

structure Valid (file : File) (f : FnDecl) (p : Plan) : Prop where
  checked : checks file f p = true
  lookupNamed : file.fnNamed? p.lookupFn.name.text = some p.lookupFn
  lookupChecked : KeyedPresence.checks file p.lookupFn p.lookupPlan = true
  lookupParams : ∃ lt kt, p.lookupFn.params = [⟨p.lookupPlan.input, lt⟩, ⟨p.lookupPlan.needle, kt⟩] ∧ lt.text = p.left.type.text
  leftList : (file.listItem? p.left.type.text).isSome = true
  lookupApart : p.lookupPlan.input.text ≠ p.lookupPlan.needle.text
  hitMiss : p.lookupPlan.hit ≠ p.lookupPlan.miss

def fromAudit (file : File) (f : FnDecl) : Option {p : Plan // Valid file f p} := do
  let [left, right] := f.params | none
  let .forValue _ _ _ _ (.path initial []) body _ := f.returnValue | none
  let [.bind _ _ (.call callee [_, .path _ [rightField]])] := body.steps.getD [] | none
  let .matchValue _ [] [miss, hit] _ := body.result | none
  let .path shared [] := hit.result | none
  let lookup ← (file.fnNamed? callee.text).attach
  let params ← (match h : lookup.val.params with
    | [a, b] => some (⟨(a, b), h⟩ : { ps : ParamDecl × ParamDecl // lookup.val.params = [ps.1, ps.2] })
    | _ => none)
  let input := params.val.1
  let needle := params.val.2
  let .forValue _ _ _ _ _ lookupBody _ := lookup.val.returnValue | none
  let .ifValue _ (.path _ [field]) _ _ _ _ _ := lookupBody.result | none
  let plan : Plan := ⟨left, right, lookup.val, ⟨⟨input.name, needle.name, field⟩, hit.tag.text, miss.tag.text⟩,
    rightField, initial.text, shared.text⟩
  if h : checks file f plan = true ∧ callee.text = lookup.val.name.text ∧
      KeyedPresence.checks file lookup.val plan.lookupPlan = true ∧
      input.type.text = left.type.text ∧
      (file.listItem? left.type.text).isSome = true ∧ input.name.text ≠ needle.name.text ∧
      hit.tag.text ≠ miss.tag.text then
    some ⟨plan, ⟨h.1, by simpa only [plan, ← h.2.1] using lookup.property, h.2.2.1,
      ⟨input.type, needle.type, by simpa [plan, input, needle] using params.property, h.2.2.2.1⟩,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
  else none

private theorem fold_sound {file : File} {type : String} {item acc : Name} {p : Plan} {f : FnDecl}
    {body : ConditionalBranch Value} {env : List (String × Result)}
    {left right : List Result} {state r : Result}
    (nsd : NoStoredDefinedOps file) (valid : Valid file f p)
    (itemApart : item.text ≠ p.left.name.text) (accApart : acc.text ≠ p.left.name.text)
    (different : item.text ≠ acc.text)
    (leftBound : env.lookup p.left.name.text = some (.list left))
    (checked : turnChecks file type item acc p body = true)
    (run : SourceEvaluatesFor file true env item.text acc.text body type (.items right) state r) :
    r = (if right.any (clash p left) then .tag p.shared [] else state) := by
  induction right generalizing state r with
  | nil =>
    cases run with
    | done => simp
    | next advance => simp [ForCursor.advance] at advance
  | cons row rest ih =>
    cases run with
    | done advance => simp [ForCursor.advance] at advance
    | next advance turn tail =>
      simp only [ForCursor.advance, Option.some.injEq, Prod.mk.injEq] at advance
      obtain ⟨rfl, rfl⟩ := advance
      have eq := turn_sound (row := row) (state := state) (left := left)
        nsd valid.lookupNamed valid.lookupChecked valid.lookupParams valid.leftList valid.lookupApart
        (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm itemApart),
          beq_eq_false_iff_ne.mpr (Ne.symm accApart), leftBound])
        (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different])
        (by simp) valid.hitMiss checked turn
      rw [eq] at tail
      rw [ih tail]
      by_cases found : clash p left row = true
      · by_cases later : rest.any (clash p left) = true <;> simp [found, later]
      · simp [found]

theorem sound {file : File} {f : FnDecl} {p : Plan} {left right : List Result} {r : Result}
    (nsd : NoStoredDefinedOps file) (valid : Valid file f p)
    (run : SourceEvaluatesBody file true (bindParams f.params [.list left, .list right])
      f.steps f.returnValue f.result.text r) :
    r = .tag (if right.any (clash p left) then p.shared else p.safe) [] := by
  have checked := valid.checked
  unfold checks at checked
  split at checked
  next first second item rows type acc initial body pos params steps value =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne] at checked
    obtain ⟨firstName, _, secondName, _, apart, rootEq, _, listed, safeEq, safeTag,
      _, itemApart, accApart, different, turn⟩ := checked
    obtain ⟨elem, listed⟩ := Option.isSome_iff_exists.mp listed
    obtain ⟨decl, declared⟩ := namedTag_sound safeTag
    rw [params, steps, value] at run
    let env := bindParams [first, second] [.list left, .list right]
    have leftBound : env.lookup p.left.name.text = some (.list left) := by
      simp [env, bindParams, firstName]
    have rightBound : env.lookup rows.text = some (.list right) := by
      simp [env, bindParams, List.lookup_cons, rootEq, beq_eq_false_iff_ne.mpr (Ne.symm apart)]
    cases run with
    | ret ev =>
      cases ev with
      | forValue _ collection cursor seed folded =>
        have known := KeyedUniqueness.boundPath (list_no_choice listed _) rightBound collection
        cases known
        simp [ForCursor.ofResult] at cursor
        subst cursor
        have init : SourceEvaluates file true env (.path initial []) f.result.text (.tag initial.text []) :=
          .tagAlone (safeEq.symm ▸ declared)
        have eq := evaluates_deterministic nsd seed init
        rw [eq, safeEq] at folded
        have result := fold_sound nsd valid (firstName ▸ itemApart) (firstName ▸ accApart)
          different leftBound turn folded
        split <;> simp_all
  next => contradiction

theorem disjoint_iff {p : Plan} {left right : List Result}
    (numeric : ∀ r ∈ right, ∃ n, rightKey p r = some (.number n)) :
    (right.any (clash p left) = false) ↔ KeyedDisjointness.Disjoint (leftKey p) (rightKey p) left right := by
  have clashes {row : Result} (member : row ∈ right) :
      clash p left row = true ↔ ∃ other ∈ left, rightKey p row = leftKey p other := by
    obtain ⟨n, key⟩ := numeric row member
    simp only [clash, key, Option.any_some, List.any_eq_true]
    refine exists_congr (fun other => and_congr_right (fun _ => ?_))
    change (leftKey p other).any (fun candidate => Op.test .equal candidate (.number n)) = true ↔ _
    cases leftKey p other with
    | none => simp
    | some candidate =>
      cases candidate <;> simp [Op.test]
      exact eq_comm
  rw [← Bool.not_eq_true, List.any_eq_true]
  constructor
  · intro no l hl r hr same
    exact no ⟨r, hr, (clashes hr).mpr ⟨l, hl, same⟩⟩
  · rintro h ⟨r, hr, found⟩
    obtain ⟨l, hl, eq⟩ := (clashes hr).mp found
    exact h l hl r hr eq

theorem signature {file : File} {f : FnDecl} {p : Plan} (valid : Valid file f p) :
    f.params.map (·.type.text) = [p.left.type.text, p.right.type.text] ∧
    (file.listItem? p.right.type.text).isSome ∧ p.safe ≠ p.shared := by
  have checked := valid.checked
  unfold checks at checked
  split at checked
  next first second item rows type acc initial body pos params steps value =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne] at checked
    obtain ⟨_, leftType, _, rightType, _, _, listType, listed, _, _, apart, _, _, _, _⟩ := checked
    exact ⟨by simp [params, leftType, rightType], by simpa [listType, rightType] using listed, apart⟩
  next => contradiction

end Buttermilk.KeyedDisjointAudit
