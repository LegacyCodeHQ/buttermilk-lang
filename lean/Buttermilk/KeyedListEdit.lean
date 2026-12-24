import Buttermilk.KeyedErasure
import Buttermilk.CompatibilityScan
import Buttermilk.PairwiseClaim

/-! Summaries for individual source edits. These are about the values actually
evaluated by a call, including its selected append arm. -/

namespace Buttermilk.KeyedListEdit

open Verification
open RelationalGuards (Path Path.read Path.names pathOf)
open KeyedDisjointness (Edit Summary)
open CompatibilityScan (callTwo)

def rowKey (field : Name) (r : Result) : Option Result := r.project [field]

private def path (name : Name) (parts : List Name) : Path :=
  ⟨name.text, parts.map Name.text⟩

private theorem readField {file : File} {env : Env} {name : Name} {parts : List Name}
    {field : Name} {ty : String} {r : Result}
    (plain : choiceOf? file ty name.text = none)
    (bound : (env.lookup name.text).isSome)
    (ev : SourceEvaluates file true env (.path name parts) ty r) :
    (path name (parts ++ [field])).read env = rowKey field r := by
  obtain ⟨value, known⟩ := Option.isSome_iff_exists.mp bound
  have projected := RelationalGuards.read_bound_path plain known ev
  simp only [rowKey, path, Path.read, known, Option.bind_some]
  rw [projectNames (b := parts ++ [field]) (by simp [Path.names, Function.comp_def]),
    RelationalGuards.project_append _ projected]

structure Effect where
  input : Path
  key : Path
  erased : Bool

def Effect.edit (effect : Effect) : Edit Path :=
  if effect.erased then .erase effect.key else .add effect.key

def Effect.Sound (file : File) (field : Name) (value : Value) (type : String) (effect : Effect) : Prop :=
  ∀ (env : Env) (r : Result) (rows : List Result),
    (env.lookup effect.key.root).isSome →
    effect.input.read env = some (.list rows) →
    SourceEvaluates file true env value type r →
    ∀ (s : Summary Path) (initial : List (Option Result)),
      s.Covers (·.read env) initial (rows.map (rowKey field)) →
      ∃ output, r = .list output ∧
        (s.step effect.edit).Covers (·.read env) initial (output.map (rowKey field))

private theorem certErase {file : File} {field : Name} {callee source key : Name}
    {sourceParts keyParts : List Name} {f : FnDecl} {input needle : ParamDecl} {type : String}
    (named : file.fnNamed? callee.text = some f)
    (params : f.params = [input, needle])
    (listed : (file.listItem? input.type.text).isSome)
    (numeric : intBacked file needle.type.text = true)
    (plain : choiceOf? file needle.type.text key.text = none)
    (apart : input.name.text ≠ needle.name.text)
    (filter : KeyedErasure.checks file f ⟨input.name, needle.name, field⟩ = true) :
    (⟨path source sourceParts, path key keyParts, true⟩ : Effect).Sound file field
      (.call callee [.path source sourceParts, .path key keyParts]) type := by
  intro env r rows keyBound before run s initial covered
  obtain ⟨xs, actual, tx, tk, types, sourceRun, keyRun, body⟩ := callTwo named run
  simp [params] at types
  obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
  obtain ⟨element, listed⟩ := Option.isSome_iff_exists.mp listed
  have inputRead := RelationalGuards.read_evaluated_path (suffix := [])
    (CompatibilityScan.list_no_choice listed _) (by simpa [path] using before) sourceRun
  simp only [Result.project, Option.some.injEq] at inputRead
  obtain ⟨n, actualEq, keyRead⟩ := RelationalGuards.read_bound_number numeric plain keyBound keyRun
  subst xs actual
  change ∃ output, r = .list output ∧
    (s.step (.erase (path key keyParts))).Covers (·.read env) initial (output.map (rowKey field))
  exact KeyedErasure.checks_covers_int filter
    (by simp [params, bindParams])
    (by simp [params, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm apart)])
    keyRead body covered

private theorem certAppend {file : File} {field : Name} {callee source row : Name}
    {sourceParts rowParts : List Name} {f : FnDecl} {input item : ParamDecl}
    {type decisionType : String} {selected : String} {added bound : Name} {decision : Value}
    (named : file.fnNamed? callee.text = some f)
    (params : f.params = [input, item])
    (listed : file.listItem? input.type.text = some item.type.text)
    (resultType : f.result.text = input.type.text)
    (plainRow : choiceOf? file item.type.text row.text = none)
    (plainParam : choiceOf? file item.type.text item.name.text = none)
    (apart : input.name.text ≠ item.name.text)
    (binderApart : bound.text ≠ item.name.text)
    (steps : ∃ ty : Name, ty.text = decisionType ∧ f.steps = [.bind bound ty decision])
    (returnAppend : KeyedUniqueness.appendedRow f.returnValue selected = some (.path added []))
    (addedName : added.text = item.name.text)
    (check : KeyedUniqueness.selectsAppend file f input.name.text selected = true) :
    (⟨path source sourceParts, path row (rowParts ++ [field]), false⟩ : Effect).Sound file field
      (.call callee [.path source sourceParts, .path row rowParts]) type := by
  intro env r rows keyBound before run s initial covered
  obtain ⟨xs, newRow, tx, tk, types, sourceRun, rowRun, body⟩ := callTwo named run
  simp [params] at types
  obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
  have inputRead := RelationalGuards.read_evaluated_path (suffix := [])
    (CompatibilityScan.list_no_choice listed _) (by simpa [path] using before) sourceRun
  simp only [Result.project, Option.some.injEq] at inputRead
  subst xs
  have key := readField (field := field) plainRow keyBound rowRun
  rcases KeyedUniqueness.selectsAppend_sound (rows := rows) check (by simp [params, bindParams]) body with
    same | ⟨_, _, _, fields, _, rowTy, resultRow, written, _, returned, element, appended, output⟩
  · refine ⟨rows, same, Summary.covers_add covered _ ?_⟩
    exact fun _ mem => Or.inl mem
  · obtain ⟨_, _, binding⟩ := steps
    rw [binding] at written
    simp only [List.cons.injEq, StepOf.bind.injEq, and_true] at written
    obtain ⟨rfl, rfl, rfl⟩ := written
    rw [returnAppend] at returned
    cases returned
    have dtype : rowTy = item.type.text := Option.some.inj ((resultType ▸ element).symm.trans listed)
    subst rowTy
    have same := KeyedUniqueness.boundPath (addedName.symm ▸ plainParam)
      (value := newRow) (by simp [params, bindParams, List.lookup_cons, addedName,
        beq_eq_false_iff_ne.mpr (Ne.symm binderApart), beq_eq_false_iff_ne.mpr (Ne.symm apart)]) appended
    subst resultRow
    refine ⟨appendItem rows newRow, output, Summary.covers_add covered _ ?_⟩
    intro value member
    simp only [appendItem, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at member
    exact member.imp id (fun eq => eq.trans key.symm)

def certify (file : File) (field : Name) (type : String) :
    (value : Value) → Option { effect : Effect // effect.Sound file field value type }
  | .call callee [.path source sourceParts, .path key keyParts] => do
    let found ← (file.fnNamed? callee.text).attach
    let f := found.val
    let pair ← (match h : f.params with
      | [input, item] => some (⟨(input, item), h⟩ : { ps : ParamDecl × ParamDecl // f.params = [ps.1, ps.2] })
      | _ => none)
    let input := pair.val.1
    let item := pair.val.2
    if h : (file.listItem? input.type.text).isSome = true ∧ intBacked file item.type.text = true ∧
        choiceOf? file item.type.text key.text = none ∧ input.name.text ≠ item.name.text ∧
        KeyedErasure.checks file f ⟨input.name, item.name, field⟩ = true then
      some ⟨⟨path source sourceParts, path key keyParts, true⟩,
        certErase found.property pair.property h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
    else
      match h : f.steps with
      | [.bind bound ty _decision] =>
        let .matchValue _ [] arms _ := f.returnValue | none
        let selected ← (arms.find? fun arm => match arm.result with | .listAppend .. => true | _ => false)
        match ret : KeyedUniqueness.appendedRow f.returnValue selected.tag.text with
        | some (.path added []) =>
          if good : file.listItem? input.type.text = some item.type.text ∧
              f.result.text = input.type.text ∧ choiceOf? file item.type.text key.text = none ∧
              choiceOf? file item.type.text item.name.text = none ∧ input.name.text ≠ item.name.text ∧
              bound.text ≠ item.name.text ∧ added.text = item.name.text ∧
              KeyedUniqueness.selectsAppend file f input.name.text selected.tag.text = true then
            some ⟨⟨path source sourceParts, path key (keyParts ++ [field]), false⟩,
              certAppend found.property pair.property good.1 good.2.1 good.2.2.1 good.2.2.2.1 good.2.2.2.2.1
                good.2.2.2.2.2.1 ⟨ty, rfl, h⟩ ret good.2.2.2.2.2.2.1 good.2.2.2.2.2.2.2⟩
          else none
        | _ => none
      | _ => none
  | _ => none

end Buttermilk.KeyedListEdit
