import Buttermilk.KeyedDisjointAudit
import Buttermilk.KeyedDisjointFlow
import Buttermilk.EveryItem
import Buttermilk.InvariantFold

/-! Recognize a conditional cross-list audit on a function's input and result,
and verify the paired list edits on every return path. -/

namespace Buttermilk.Verification.KeyedDisjointClaim

open RelationalGuards (Path)
open KeyedDisjointFlow (Info Side Model)
open KeyedDisjointAudit (Plan)

private def path (root : Name) (fields : List Name) : Path :=
  ⟨root.text, fields.map Name.text⟩

private def start (f : FnDecl) (l r : Path) : KeyedDisjointFlow.State :=
  ⟨f.params.map (·.name.text), [(l, ⟨.left, {}⟩), (r, ⟨.right, {}⟩)]⟩

private structure Site where
  root : Name
  left : List Name
  right : List Name
  afterLeft : List Name
  afterRight : List Name

private def Site.rule (site : Site) : InvariantFold.Rule :=
  ⟨site.root.text, [site.left.map Name.text, site.right.map Name.text],
    [site.afterLeft.map Name.text, site.afterRight.map Name.text]⟩

private def siteFor (audit safe : String) (c : Claim) : Option Site :=
  match c.each, c.given, c.holds with
  | none, some (.compare (.call before [.path root left, .path other right]) .eq (.path tag [])),
    .compare (.call after [.path l afterLeft, .path r afterRight]) .eq (.path tagAfter []) =>
    if before.text == audit && after.text == audit && tag.text == safe && tagAfter.text == safe &&
        root.text == other.text && l.text == "result" && r.text == "result" then
      some ⟨root, left, right, afterLeft, afterRight⟩
    else none
  | _, _, _ => none

private def lookupRule (audit safe : String) (f : FnDecl) : Option InvariantFold.Rule :=
  f.claims.findSome? fun c => (siteFor audit safe c).map Site.rule

private def nativeRule (file : File) (audit : String) (p : Plan) (f : FnDecl) (r : InvariantFold.Rule) : Bool :=
  f.claims.any fun c => (siteFor audit p.safe c).any fun site =>
    site.rule == r &&
      KeyedDisjointFlow.checks file p.lookupPlan.field site.afterLeft site.afterRight 64
        (start f (path site.root site.left) (path site.root site.right)) f.result.text f.steps f.returnValue

private def select (file : File) (f : FnDecl) (c : Claim) : Bool :=
  match c.each, c.given, c.holds with
  | none, some (.compare (.call before [.path l lp, .path r rp]) .eq (.path tag [])),
    .compare (.call after [.path sl ls, .path sr rs]) .eq (.path other []) =>
    (file.fnNamed? before.text).any fun audit =>
      (KeyedDisjointAudit.fromAudit file audit).any fun found =>
        let p := found.val
        before.text == after.text && sl.text == "result" && sr.text == "result" &&
        l.text != "result" && r.text != "result" &&
        tag.text == p.safe && other.text == p.safe && tag.text != "result" &&
        !f.params.any (·.name.text == tag.text) &&
        p.lookupPlan.field.text == p.rightField.text &&
        OrderingClaim.inputType file f.params l lp == some p.left.type.text &&
        OrderingClaim.inputType file f.params r rp == some p.right.type.text &&
        followParts file f.result.text ls == some p.left.type.text &&
        followParts file f.result.text rs == some p.right.type.text &&
        ((file.listItem? p.right.type.text).bind (fun elem => followParts file elem [p.rightField])).any (intBacked file) &&
        (KeyedDisjointFlow.checks file p.lookupPlan.field ls rs 64 (start f (path l lp) (path r rp))
          f.result.text f.steps f.returnValue ||
          (l.text == r.text && InvariantFold.verifies file (lookupRule before.text p.safe)
            (nativeRule file before.text p) f (Site.rule ⟨l, lp, rp, ls, rs⟩)))
  | _, _, _ => false

def proves (file : File) (f : FnDecl) (c : Claim) : Bool := select file f c

def Answers (file : File) (f : FnDecl) (c : Claim) (args : List Result) (r : Result) : Prop :=
  proves file f c = true →
    let env := ("result", r) :: bindParams f.params args
    (c.given.bind (conditionValue file env)).isSome = true ∧ (conditionValue file env c.holds).isSome = true

private theorem listShape {file : File} {type : String} {r : Result}
    (listed : (file.listItem? type).isSome) (shape : HasShape file r type) :
    ∃ rows, r = .list rows ∧ ∀ elem ∈ rows, HasShape file elem ((file.listItem? type).getD "") := by
  obtain ⟨element, listed⟩ := Option.isSome_iff_exists.mp listed
  obtain ⟨decl, item, nonEmpty, named, body, elementEq⟩ := File.listItem_some listed
  cases shape with
  | list named' body' _ _ shapes =>
    rw [named] at named'
    cases named'
    rw [body] at body'
    cases body'
    refine ⟨_, rfl, ?_⟩
    intro row member
    simpa [listed, elementEq] using EveryItem.shapeItem shapes row member
  | range found _ _ _ => cases decl; simp_all [File.rangeItem?]
  | number named' body' _ | decimal named' body' _ | text named' body' _ | parts named' body' _ | tag named' body' _ _ =>
    rw [named] at named'
    cases named'
    simp [body] at body'

private theorem inputRows {file : File} {f : FnDecl} {args : List Result} {root : Name} {fields : List Name} {type : String}
    (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (typed : OrderingClaim.inputType file f.params root fields = some type)
    (listed : (file.listItem? type).isSome) :
    root.text ∈ f.params.map (·.name.text) ∧
      ∃ rows, (path root fields).read (bindParams f.params args) = some (.list rows) ∧
        ∀ elem ∈ rows, HasShape file elem ((file.listItem? type).getD "") := by
  unfold OrderingClaim.inputType at typed
  cases found : f.params.find? (·.name.text == root.text) <;> simp only [found, Option.bind_eq_bind,
    Option.bind_none, Option.bind_some] at typed <;> try contradiction
  rename_i param
  have label : param.name.text = root.text := beq_iff_eq.mp (List.find?_some (p := fun x : ParamDecl => x.name.text == root.text) found)
  have member := List.mem_of_find?_eq_some found
  refine ⟨List.mem_map.mpr ⟨param, member, label⟩, ?_⟩
  obtain ⟨value, read, shape⟩ := shapedParameter shapes found
  obtain ⟨part, projected, partShape⟩ := project_shape file listOK fields value _ _ shape typed
  obtain ⟨rows, rfl, items⟩ := listShape listed partShape
  refine ⟨rows, ?_, items⟩
  simp only [path, Path.read, read, Option.bind_some]
  exact (projectNames (by simp [Path.names, Function.comp_def])).trans projected

private theorem startModel {f : FnDecl} {args : List Result}
    {field : Name} {l r : Path} {left right : List Result}
    (bound : ∀ name ∈ f.params.map (·.name.text), ((bindParams f.params args).lookup name).isSome)
    (lLocal : l.root ∈ f.params.map (·.name.text)) (rLocal : r.root ∈ f.params.map (·.name.text))
    (lRead : l.read (bindParams f.params args) = some (.list left))
    (rRead : r.read (bindParams f.params args) = some (.list right)) :
    Model field (fun | .left => left.map (KeyedListEdit.rowKey field) | .right => right.map (KeyedListEdit.rowKey field))
      (start f l r) (bindParams f.params args) := by
  constructor
  · exact bound
  · intro addr info lookup
    simp only [start, List.lookup_cons] at lookup
    split at lookup
    · rename_i same
      have eq := beq_iff_eq.mp same
      cases lookup
      subst addr
      exact ⟨lLocal, by simp, left, lRead, KeyedDisjointness.Summary.covers_initial _ _⟩
    · split at lookup
      · rename_i same
        have eq := beq_iff_eq.mp same
        cases lookup
        subst addr
        exact ⟨rLocal, by simp, right, rRead, KeyedDisjointness.Summary.covers_initial _ _⟩
      · contradiction

private theorem inputsBound {params : List ParamDecl} {args : List Result}
    (arity : params.length = args.length) :
    ∀ name ∈ params.map (·.name.text), ((bindParams params args).lookup name).isSome := by
  induction params generalizing args with
  | nil => simp
  | cons param rest ih =>
    cases args with
    | nil => simp at arity
    | cons value tail =>
      simp only [List.length_cons, Nat.succ.injEq] at arity
      intro name mem
      simp only [List.map_cons, List.mem_cons] at mem
      by_cases same : name = param.name.text
      · simp [bindParams, same]
      · simpa [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr same] using
          ih arity name (mem.resolve_left same)

private theorem shapedArity {file : File} {params : List ParamDecl} {args : List Result} :
    ShapeArgs file args params → params.length = args.length
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ (shapedArity tail)

private def invariant (p : Plan) : List (Option Result) → Prop
  | [some (.list left), some (.list right)] =>
    KeyedDisjointness.Disjoint id id (left.map (KeyedListEdit.rowKey p.lookupPlan.field))
      (right.map (KeyedListEdit.rowKey p.lookupPlan.field))
  | _ => False

private theorem nativeRule_sound {file : File} {audit : String} {p : Plan} :
    InvariantFold.ValidBase file (invariant p) (lookupRule audit p.safe) (nativeRule file audit p) := by
  intro f rule args result root _ checked arity bound valid run
  obtain ⟨c, _, found⟩ := List.any_eq_true.mp checked
  obtain ⟨site, _, same⟩ := (Option.any_eq_true ..).mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨rfl, proved⟩ := same
  let field := p.lookupPlan.field
  change (bindParams f.params args).lookup site.root.text = some root at bound
  have prior : invariant p [root.project site.left, root.project site.right] := by
    change invariant p (InvariantFold.read root ([site.left, site.right].map (·.map Name.text))) at valid
    rw [InvariantFold.read_mapped] at valid
    exact valid
  have ⟨left, right, lRead, rRead, disjoint⟩ :
      ∃ l r, root.project site.left = some (.list l) ∧ root.project site.right = some (.list r) ∧
        KeyedDisjointness.Disjoint id id (l.map (KeyedListEdit.rowKey field)) (r.map (KeyedListEdit.rowKey field)) := by
    cases a : root.project site.left with
    | none => simp [a, invariant] at prior
    | some value =>
      cases value <;> try (simp [a, invariant] at prior)
      case list l =>
        cases b : root.project site.right with
        | none => simp [a, b, invariant] at prior
        | some other =>
          cases other <;> try (simp [a, b, invariant] at prior)
          case list r =>
            exact ⟨l, r, rfl, rfl, by simpa [a, b, invariant, field] using prior⟩
  have rootLocal : site.root.text ∈ f.params.map (·.name.text) := by
    have existsParam : ∀ ps vs, (bindParams ps vs).lookup site.root.text = some root →
        site.root.text ∈ ps.map (·.name.text) := by
      intro ps
      induction ps with
      | nil => intro vs h; cases vs <;> simp [bindParams] at h
      | cons x rest ih =>
        intro vs h
        cases vs with
        | nil => simp [bindParams] at h
        | cons value tail =>
          by_cases same : site.root.text = x.name.text
          · simp [same]
          · exact List.mem_cons_of_mem _ (ih tail (by
              simpa [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr same] using h))
    exact existsParam _ _ bound
  have atPath {parts : List Name} {rows : List Result} (read : root.project parts = some (.list rows)) :
      (path site.root parts).read (bindParams f.params args) = some (.list rows) := by
    simp only [path, Path.read, Site.rule, bound, Option.bind_some]
    exact (projectNames (by simp [Path.names, Function.comp_def])).trans read
  obtain ⟨xs, ys, lx, ry, kept⟩ := KeyedDisjointFlow.checks_sound
    (startModel (inputsBound arity) rootLocal rootLocal (atPath lRead) (atPath rRead)) disjoint proved run
  change invariant p (InvariantFold.read result ([site.afterLeft, site.afterRight].map (·.map Name.text)))
  rw [InvariantFold.read_mapped]
  simpa [invariant, lx, ry, field] using kept

private theorem callValue {file : File} {audit : FnDecl} {p : Plan} {env : Env}
    {callee l r tag : Name} {lp rp : List Name} {left right : List Result}
    (nsd : NoStoredDefinedOps file) (valid : KeyedDisjointAudit.Valid file audit p)
    (named : file.fnNamed? callee.text = some audit)
    (lRead : (path l lp).read env = some (.list left))
    (rRead : (path r rp).read env = some (.list right))
    (tagEq : tag.text = p.safe) (tagAbsent : env.lookup tag.text = none)
    (numeric : ∀ row ∈ right, ∃ n, KeyedDisjointAudit.rightKey p row = some (.number n))
    (answered : (conditionValue file env (.compare (.call callee [.path l lp, .path r rp]) .eq (.path tag []))).isSome = true) :
    ∃ verdict, conditionValue file env (.compare (.call callee [.path l lp, .path r rp]) .eq (.path tag [])) = some verdict ∧
      (verdict = true ↔ KeyedDisjointness.Disjoint (KeyedDisjointAudit.leftKey p)
        (KeyedDisjointAudit.rightKey p) left right) := by
  have safeAbsent := tagEq ▸ tagAbsent
  obtain ⟨sig, rightList, apart⟩ := KeyedDisjointAudit.signature valid
  obtain ⟨_, leftListed⟩ := Option.isSome_iff_exists.mp valid.leftList
  obtain ⟨_, rightListed⟩ := Option.isSome_iff_exists.mp rightList
  generalize val : evalSourceValue file true claimFuel env (.call callee [.path l lp, .path r rp]) "" = value at answered ⊢
  have evaluated : claimValue file env (.call callee [.path l lp, .path r rp]) = value.map ClaimValue.ofResult := by
    simp [claimValue, val]
  cases value with
  | none => simp [conditionValue, evaluated] at answered
  | some value =>
    obtain ⟨xs, ys, tx, ty, types, leftRun, rightRun, result⟩ :=
      CompatibilityScan.callTwo named (evalSourceValue_sound file true claimFuel env _ _ _ val)
    rw [sig] at types
    simp only [List.cons.injEq, and_true] at types
    obtain ⟨rfl, rfl⟩ := types.symm
    have leftValue := RelationalGuards.read_evaluated_path (suffix := [])
      (CompatibilityScan.list_no_choice leftListed _) (by simpa [path] using lRead) leftRun
    have rightValue := RelationalGuards.read_evaluated_path (suffix := [])
      (CompatibilityScan.list_no_choice rightListed _) (by simpa [path] using rRead) rightRun
    simp only [Result.project, Option.some.injEq] at leftValue rightValue
    rw [leftValue, rightValue] at result
    have status := KeyedDisjointAudit.sound nsd valid result
    rw [status] at evaluated
    have correct := KeyedDisjointAudit.disjoint_iff (left := left) numeric
    split at evaluated
    · rename_i hit
      exact ⟨false, by simp [conditionValue, evaluated, claimValue, safeAbsent, tagEq,
        ClaimValue.ofResult, compareClaim, Ne.symm apart], by simp [hit] at correct; simp [correct]⟩
    · rename_i miss
      exact ⟨true, by simp [conditionValue, evaluated, claimValue, safeAbsent, tagEq,
        ClaimValue.ofResult, compareClaim], by simp [miss] at correct; simp [correct]⟩

private theorem numericRows {file : File} {p : Plan} {right : List Result}
    (listOK : ListOK file)
    (typed : ((file.listItem? p.right.type.text).bind (fun elem => followParts file elem [p.rightField])).any (intBacked file))
    (rows : ∀ v ∈ right, HasShape file v ((file.listItem? p.right.type.text).getD "")) :
    ∀ row ∈ right, ∃ n, KeyedDisjointAudit.rightKey p row = some (.number n) := by
  intro row mem
  have shape := rows row mem
  cases listed : file.listItem? p.right.type.text <;> simp [listed] at typed shape
  exact EveryItem.resultNumber listOK typed shape

theorem proves_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {r : Result}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (answers : Answers file f c args r)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (checked : proves file f c = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    c.each = none ∧ expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  have answered := answers checked
  unfold proves select at checked
  split at checked
  next before l lp w wp tag after sl ls sr rs other each given holds =>
    obtain ⟨audit, named, found⟩ := (Option.any_eq_true ..).mp checked
    obtain ⟨⟨p, valid⟩, _, logic⟩ := (Option.any_eq_true ..).mp found
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at logic
    obtain ⟨sameFn, leftResult, rightResult, leftInput, rightInput, goodTag, goodOther, tagApart, absent,
      sameField, leftType, rightType, leftOutType, rightOutType, numeric, flow⟩ := logic
    obtain ⟨_, rightList, _⟩ := KeyedDisjointAudit.signature valid
    obtain ⟨leftLocal, left, leftRead, _⟩ := inputRows listOK shapes leftType valid.leftList
    obtain ⟨rightLocal, right, rightRead, rightShapes⟩ := inputRows listOK shapes rightType rightList
    obtain ⟨leftValue, leftProjected, leftShape⟩ := project_shape file listOK ls r _ _ shape leftOutType
    obtain ⟨rightValue, rightProjected, rightShape⟩ := project_shape file listOK rs r _ _ shape rightOutType
    obtain ⟨leftOut, rfl, _⟩ := listShape valid.leftList leftShape
    obtain ⟨rightOut, rfl, rightOutShapes⟩ := listShape rightList rightShape
    let env := ("result", r) :: bindParams f.params args
    have lift {n : Name} {fields : List Name} {rows : List Result} (apart : n.text ≠ "result")
        (read : (path n fields).read (bindParams f.params args) = some (.list rows)) :
        (path n fields).read env = some (.list rows) := by
      simpa [env, path, Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using read
    have resultRead {n : Name} {fields : List Name} {rows : List Result} (root : n.text = "result")
        (read : r.project fields = some (.list rows)) :
        (path n fields).read env = some (.list rows) := by
      simp only [env, path, Path.read, root, List.lookup_cons, beq_self_eq_true, Option.bind_some]
      exact (projectNames (by simp [Path.names, Function.comp_def])).trans read
    have tagRead : env.lookup tag.text = none := by
      simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr tagApart, absentInput _ _ _ absent]
    have otherRead : env.lookup other.text = none := by simpa [goodTag, goodOther] using tagRead
    obtain ⟨initial, initialValue, initialMeaning⟩ :=
      callValue nsd valid named (lift leftInput leftRead) (lift rightInput rightRead) goodTag tagRead
        (numericRows listOK numeric rightShapes) (by simpa [given, env] using answered.1)
    obtain ⟨updated, updatedValue, updatedMeaning⟩ :=
      callValue nsd valid (sameFn ▸ named) (resultRead leftResult leftProjected) (resultRead rightResult rightProjected)
        goodOther otherRead (numericRows listOK numeric rightOutShapes) (by simpa [holds, env] using answered.2)
    refine ⟨each, ?_⟩
    cases initial
    · simp [expressionTrue, env, given, holds, initialValue, updatedValue]
    · have compatible := initialMeaning.mp rfl
      have sameKey : KeyedDisjointAudit.rightKey p = KeyedListEdit.rowKey p.lookupPlan.field := by
        funext value
        exact projectNames (by simp [sameField])
      have prior : KeyedDisjointness.Disjoint id id (left.map (KeyedListEdit.rowKey p.lookupPlan.field))
          (right.map (KeyedListEdit.rowKey p.lookupPlan.field)) := by
        intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        simpa [KeyedDisjointAudit.leftKey, KeyedListEdit.rowKey, sameKey] using compatible x hx y hy
      have kept : KeyedDisjointness.Disjoint id id
          (leftOut.map (KeyedListEdit.rowKey p.lookupPlan.field))
          (rightOut.map (KeyedListEdit.rowKey p.lookupPlan.field)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at flow
        rcases flow with original | ⟨sameRoot, modular⟩
        · obtain ⟨xs, ys, lx, ry, kept⟩ := KeyedDisjointFlow.checks_sound
            (startModel (inputsBound (shapedArity shapes)) leftLocal rightLocal leftRead rightRead) prior original run
          rw [leftProjected] at lx
          rw [rightProjected] at ry
          cases lx
          cases ry
          exact kept
        · have rightRead : (path l wp).read (bindParams f.params args) = some (.list right) := by
            simpa [path, sameRoot] using rightRead
          unfold path Path.read at leftRead
          obtain ⟨value, bound, lpEq⟩ := Option.bind_eq_some_iff.mp leftRead
          simp only [path, Path.read, bound, Option.bind_some] at rightRead
          have beforeLeft : value.project lp = some (.list left) :=
            (projectNames (by simp [path, Path.names, Function.comp_def])).trans lpEq
          have beforeRight : value.project wp = some (.list right) :=
            (projectNames (by simp [Path.names, Function.comp_def])).trans rightRead
          have givenInput : invariant p (InvariantFold.read value (Site.rule ⟨l, lp, wp, ls, rs⟩).before) := by
            change invariant p (InvariantFold.read value ([lp, wp].map (·.map Name.text)))
            rw [InvariantFold.read_mapped]
            simpa [invariant, beforeLeft, beforeRight] using prior
          have output := InvariantFold.verifies_sound nativeRule_sound modular bound givenInput run
          change invariant p (InvariantFold.read r ([ls, rs].map (·.map Name.text))) at output
          rw [InvariantFold.read_mapped] at output
          simpa [invariant, leftProjected, rightProjected] using output
      have invariant : KeyedDisjointness.Disjoint (KeyedDisjointAudit.leftKey p)
          (KeyedDisjointAudit.rightKey p) leftOut rightOut := by
        intro x hx y hy
        simpa [KeyedDisjointAudit.leftKey, KeyedListEdit.rowKey, sameKey] using
          kept _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
      simp [expressionTrue, env, given, holds, initialValue, updatedValue, updatedMeaning.mpr invariant]
  next => contradiction

end Buttermilk.Verification.KeyedDisjointClaim
