import Buttermilk.RetainedRows
import Buttermilk.FilteredPrefix
import Buttermilk.KeyedPresence
import Buttermilk.EveryItem
import Buttermilk.ChoiceOrderFold

/-! A checked key lookup witnesses the presence of every row on a retained prefix. -/

namespace Buttermilk.Verification.RetainedRowsClaim

open RelationalGuards (Path Path.read)
open InvariantFold (Rule)

private def ruleFor (_f : FnDecl) (c : Claim) : Option Rule :=
  match c.each, c.holds with
  | some ⟨item, .path input before⟩,
      .compare (.call _ [.path output after, .path row [_]]) .eq (.path _ []) =>
    if input.text != "result" && item.text != "result" && item.text != input.text &&
        output.text == "result" && row.text == item.text then
      some ⟨input.text, [before.map Name.text], [after.map Name.text]⟩
    else none
  | _, _ => none

private def lookupRule (fn : FnDecl) : Option Rule := fn.claims.findSome? (ruleFor fn)

private def lookupOK (file : File) (callee : FnDecl) (field hit result row : Name) : Bool :=
  match callee.params, callee.returnValue with
  | [list, key], .forValue _ _ _ _ (.path miss []) _ _ =>
    list.name.text != key.name.text &&
    (file.listItem? list.type.text).isSome && intBacked file key.type.text &&
    (choiceOf? file list.type.text result.text).isNone &&
    (choiceOf? file key.type.text row.text).isNone &&
    KeyedPresence.checks file callee ⟨⟨list.name, key.name, field⟩, hit.text, miss.text⟩
  | _, _ => false

private def flowOK (file : File) (f : FnDecl) (rule : Rule) (field : Name) (item : String)
    (condition : Option Condition) : Bool :=
  match condition with
  | none => RetainedRows.verifies file field lookupRule f rule
  | some (.compare (.path row [key]) .ne (.path exception parts)) =>
    row.text == item && key.text == field.text &&
    exception.text != "result" && exception.text != item &&
    f.params.any (·.name.text == exception.text) &&
    FilteredPrefix.verifies file field lookupRule f rule ⟨exception.text, parts.map Name.text⟩
  | _ => false

private def checks (file : File) (f : FnDecl) (c : Claim) (rule : Rule) : Bool :=
  match c.each, c.holds with
  | some ⟨_, .path input before⟩,
      .compare (.call lookup [.path output _, .path row [field]]) .eq (.path hit []) =>
    (EveryItem.itemType file f input before).isSome &&
    hit.text != output.text && hit.text != row.text &&
    !f.params.any (·.name.text == hit.text) &&
    (file.fnNamed? lookup.text).any (fun callee => lookupOK file callee field hit output row) &&
    flowOK file f rule field row.text c.given
  | _, _ => false

def proves (file : File) (f : FnDecl) (c : Claim) : Bool :=
  (ruleFor f c).any (checks file f c)

def Answers (file : File) (f : FnDecl) (c : Claim) (args : List Result) (r : Result) : Prop :=
  ∀ item root parts rows, c.each = some ⟨item, .path root parts⟩ →
    ((bindParams f.params args).lookup root.text).bind (·.project parts) = some (.list rows) →
    ∀ row ∈ rows,
      let env := (item.text, row) :: ("result", r) :: bindParams f.params args
      (conditionValue file env c.holds).isSome = true ∧
        ∀ condition, c.given = some condition → (conditionValue file env condition).isSome = true

private theorem arity {file : File} : ∀ {args params}, ShapeArgs file args params → params.length = args.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => congrArg Nat.succ (arity rest)

private theorem noEnvTag {f : FnDecl} {args : List Result} {tag : String}
    (absent : f.params.any (·.name.text == tag) = false) :
    (bindParams f.params args).lookup tag = none := by
  generalize f.params = ps at *
  induction ps generalizing args with
  | nil => cases args <;> rfl
  | cons p ps ih =>
    cases args with
    | nil => rfl
    | cons a args =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at absent
      have neq : tag ≠ p.name.text := Ne.symm (beq_eq_false_iff_ne.mp absent.1)
      simp [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr neq, ih absent.2]

private theorem present_sound {file : File} {lookup output row key hit : Name} {fields : List Name}
    {fn : FnDecl} {env : List (String × Result)} {result member value : Result} {rows : List Result}
    (nsd : NoStoredDefinedOps file)
    (named : file.fnNamed? lookup.text = some fn)
    (checked : lookupOK file fn key hit output row = true)
    (outBound : env.lookup output.text = some result) (rowBound : env.lookup row.text = some member)
    (projected : result.project fields = some (.list rows))
    (found : member ∈ rows)
    (run : SourceEvaluates file true env (.call lookup [.path output fields, .path row [key]]) "" value) :
    value = .tag hit.text [] := by
  unfold lookupOK at checked
  split at checked
  next list needle item collection ty acc miss body pos params returned =>
    simp only [Bool.and_eq_true, and_assoc, bne_iff_ne, Option.isNone_iff_eq_none] at checked
    obtain ⟨apart, _, numeric, plainList, plainKey, checker⟩ := checked
    obtain ⟨xs, id, tx, tk, types, readList, readKey, ran⟩ := CompatibilityScan.callTwo named run
    simp only [params, List.map_cons, List.map_nil, List.cons.injEq, and_true] at types
    obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
    have sameList := RelationalGuards.read_bound_path plainList outBound readList
    rw [projected, Option.some.injEq] at sameList
    subst xs
    obtain ⟨number, rfl, sameKey⟩ := RelationalGuards.read_bound_number numeric plainKey
      (by simp [rowBound]) readKey
    have fieldValue : member.project [key] = some (.number number) := by
      simp only [Path.read, rowBound, Option.bind_some] at sameKey
      exact (projectNames (by simp [Path.names])).trans sameKey
    have answer := KeyedPresence.checks_sound (rows := rows) (needle := .number number) nsd checker
      (by simp [params, bindParams])
      (by simp [params, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm apart)]) ran
    have keyMatches : KeyedErasure.keyMatches key (.number number) member = true := by
      simp [KeyedErasure.keyMatches, fieldValue, Op.test]
    rw [List.any_eq_true.mpr ⟨member, found, keyMatches⟩] at answer
    exact answer
  next => contradiction

private theorem paramBound {file : File} {params : List ParamDecl} {args : List Result} {root : String}
    (shapes : ShapeArgs file args params) (member : root ∈ params.map (·.name.text)) :
    ((bindParams params args).lookup root).isSome = true := by
  induction shapes with
  | nil => simp at member
  | @cons a as p ps _ _ ih =>
    simp only [List.map_cons, List.mem_cons] at member
    by_cases same : root = p.name.text
    · simp [bindParams, same]
    · simpa [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr same] using ih (member.resolve_left same)

private theorem flow_sound {file : File} {f : FnDecl} {rule : Rule} {args : List Result}
    {condition : Option Condition} {field : Name} {item : String} {before after : List Name}
    {base out : Result} {original : List Result}
    (pathsIn : rule.before = [before.map Name.text]) (pathsOut : rule.after = [after.map Name.text])
    (bound : (bindParams f.params args).lookup rule.input = some base)
    (first : base.project before = some (.list original))
    (shapes : ShapeArgs file args f.params) (checked : flowOK file f rule field item condition = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text out) :
    ∃ rows, out.project after = some (.list rows) ∧
      ∀ v ∈ original,
        (condition = none ∨ condition.map (conditionValue file ((item, v) :: ("result", out) :: bindParams f.params args)) =
            some (some true)) → v ∈ rows := by
  unfold flowOK at checked
  split at checked
  · obtain ⟨tail, read⟩ := RetainedRows.verifies_sound pathsIn pathsOut checked (arity shapes) bound first run
    exact ⟨_, read, fun v present _ => List.mem_append_left _ present⟩
  next _written row key exception parts =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne] at checked
    obtain ⟨rowName, sameField, notResult, notItem, localKey, recognized⟩ := checked
    obtain ⟨p, member, eq⟩ := List.any_eq_true.mp localKey
    have keyBound := paramBound shapes (List.mem_map.mpr ⟨p, member, beq_iff_eq.mp eq⟩)
    obtain ⟨n, actual, tail, preserved⟩ := FilteredPrefix.verifies_sound
      pathsIn pathsOut recognized bound first keyBound run
    refine ⟨_, preserved, fun v seen active => List.mem_append_left _ (List.mem_filter.mpr ⟨seen, ?_⟩)⟩
    rcases active with empty | yes
    · contradiction
    simp only [Option.map_some, Option.some.injEq] at yes
    let env := (item, v) :: ("result", out) :: bindParams f.params args
    have lookup : env.lookup exception.text = (bindParams f.params args).lookup exception.text := by
      simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr notItem, beq_eq_false_iff_ne.mpr notResult]
    have compareKey : claimValue file env (.path exception parts) = some (.int n) := by
      unfold Path.read at actual
      cases found : (bindParams f.params args).lookup exception.text with
      | none => simp [found] at actual
      | some value =>
        simp only [found, Option.bind_some] at actual
        have read : value.project parts = some (.number n) :=
          (projectNames (by simp [Path.names, Function.comp_def])).trans actual
        simp [claimValue, lookup, found, read, ClaimValue.ofResult]
    have rowValue : claimValue file env (.path row [key]) =
        (v.project [field]).map ClaimValue.ofResult := by
      simp only [claimValue, env]
      rw [rowName]
      simp only [List.lookup_cons, beq_self_eq_true]
      rw [projectNames (b := [field]) (by simp [sameField])]
    change conditionValue file env (.compare (.path row [key]) .ne (.path exception parts)) = some true at yes
    simp only [conditionValue, rowValue, compareKey] at yes
    cases projected : v.project [field] with
    | none => simp [KeyedErasure.keyMatches, projected]
    | some id =>
      simp only [projected, Option.map_some] at yes
      cases id <;> simp_all [ClaimValue.ofResult, compareClaim, KeyedErasure.keyMatches, Op.test]
  next => contradiction

theorem proves_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {out : Result}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params)
    (checked : proves file f c = true) (answers : Answers file f c args out)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text out) :
    ∃ (item input : Name) (before : List Name) (original : List Result),
      c.each = some ⟨item, .path input before⟩ ∧ input.text ≠ "result" ∧
      ((bindParams f.params args).lookup input.text).bind (·.project before) = some (.list original) ∧
      ∀ row ∈ original, expressionTrue file ((item.text, row) :: ("result", out) :: bindParams f.params args) c = true := by
  obtain ⟨rule, recognized, verified⟩ := (Option.any_eq_true ..).mp checked
  unfold ruleFor at recognized
  split at recognized
  next item input before lookup output after row field hit each holds =>
    split at recognized
    · rename_i well
      cases recognized
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at well
      obtain ⟨⟨⟨⟨inputName, itemName⟩, _⟩, outputName⟩, rowName⟩ := well
      simp only [checks, each, holds, Bool.and_eq_true, and_assoc, bne_iff_ne, Bool.not_eq_true',
        Option.isSome_iff_exists] at verified
      obtain ⟨⟨type, typed⟩, hitOutput, hitRow, hitAll, selected, flow⟩ := verified
      obtain ⟨callee, named, lookupChecks⟩ := (Option.any_eq_true ..).mp selected
      obtain ⟨original, read, _⟩ := EveryItem.inputItems listOK shapes typed
      obtain ⟨base, based, baseRead⟩ := Option.bind_eq_some_iff.mp read
      have flow := show flowOK file f _ field item.text c.given = true from by simpa [rowName] using flow
      obtain ⟨rows, outputRead, retains⟩ := flow_sound rfl rfl based baseRead shapes flow run
      refine ⟨item, input, before, original, each, inputName, read, ?_⟩
      intro member present
      let env := (item.text, member) :: ("result", out) :: bindParams f.params args
      have outBound : env.lookup output.text = some out := by
        simp [env, outputName, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm itemName)]
      have rowBound : env.lookup row.text = some member := by simp [env, rowName]
      have unbound : env.lookup hit.text = none := by
        simp [env, List.lookup_cons, beq_eq_false_iff_ne.mpr (rowName ▸ hitRow),
          beq_eq_false_iff_ne.mpr (outputName ▸ hitOutput), noEnvTag hitAll]
      have answered := answers item input before original each read member present
      have hasAnswer : (conditionValue file env c.holds).isSome = true := answered.1
      rw [holds] at hasAnswer
      have guarded : c.given.map (conditionValue file env) = none ∨
          c.given.map (conditionValue file env) = some (some true) ∨
          c.given.map (conditionValue file env) = some (some false) := by
        cases premise : c.given with
        | none => exact Or.inl rfl
        | some condition =>
          have existsAnswer := answered.2 condition premise
          cases value : conditionValue file env condition with
          | none =>
            change (conditionValue file env condition).isSome = true at existsAnswer
            simp [value] at existsAnswer
          | some b => cases b <;> simp [value]
      by_cases denied : c.given.map (conditionValue file env) = some (some false)
      · change expressionTrue file env c = true
        simpa [expressionTrue, denied, holds] using hasAnswer
      have allowed : c.given.map (conditionValue file env) = none ∨
          c.given.map (conditionValue file env) = some (some true) := by
        rcases guarded with none | yes | no
        · exact Or.inl none
        · exact Or.inr yes
        · exact (denied no).elim
      have presentAfter : member ∈ rows := retains member present (allowed.imp (by simp) id)
      let call := Value.call lookup [.path output after, .path row [field]]
      cases known : evalSourceValue file true claimFuel env call "" with
      | none =>
        have absent : claimValue file env call = none := by simp [call, claimValue, known]
        change (conditionValue file env (.compare call .eq (.path hit []))).isSome = true at hasAnswer
        simp [conditionValue, absent] at hasAnswer
      | some value =>
        have result := present_sound nsd named lookupChecks outBound rowBound outputRead
          presentAfter (evalSourceValue_sound file true claimFuel env _ _ _ known)
        have actual : claimValue file env call = some (.other (.tag hit.text [])) := by
          simp [call, claimValue, known, result, ClaimValue.ofResult]
        have exactly : c.holds = .compare call .eq (.path hit []) := holds
        change expressionTrue file env c = true
        rcases allowed with absent | yes
        · simp [expressionTrue, absent, exactly, conditionValue, actual, claimValue, unbound, compareClaim]
        · simp [expressionTrue, yes, exactly, conditionValue, actual, claimValue, unbound, compareClaim]
    · contradiction
  next => contradiction

end Buttermilk.Verification.RetainedRowsClaim
