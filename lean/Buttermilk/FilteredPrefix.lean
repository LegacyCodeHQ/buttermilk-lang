import Buttermilk.RetainedRows
import Buttermilk.RankedRecordDrain

/-! A checked filter followed by an append-only fold preserves its surviving
rows, in order and with their payloads. -/

namespace Buttermilk.Verification.FilteredPrefix

open InvariantFold (Rule names)
open RelationalGuards (Path Path.read)

private def prepared (file : File) (field : Name) (parts : List Name) (f : FnDecl) : Bool :=
  match f.params, f.steps with
  | [list, key], [] =>
    list.name.text != key.name.text &&
    (ProjectedValue.site file parts f.result.text f.returnValue).any fun site =>
      site.remaining.isEmpty &&
      (KeyedListEdit.certifyExact file field site.type site.value).any fun cert =>
        cert.val.erased &&
        decide (cert.val.input = ⟨list.name.text, parts.map Name.text⟩) &&
        decide (cert.val.key = ⟨key.name.text, []⟩)
  | _, _ => false

private theorem prepared_sound {file : File} {field : Name} {parts : List Name} {f : FnDecl}
    {input key result : Result} {original : List Result}
    (checked : prepared file field parts f = true)
    (earlier : input.project parts = some (.list original))
    (run : SourceEvaluatesBody file true (bindParams f.params [input, key]) f.steps f.returnValue f.result.text result) :
    ∃ n : Int, key = .number n ∧
      result.project parts = some (.list (original.filter fun row => !KeyedErasure.keyMatches field (.number n) row)) := by
  unfold prepared at checked
  split at checked
  next first second params steps =>
    simp only [Bool.and_eq_true, bne_iff_ne] at checked
    obtain ⟨apart, chose⟩ := checked
    obtain ⟨site, found, proof⟩ := (Option.any_eq_true ..).mp chose
    obtain ⟨empty, cert⟩ := Bool.and_eq_true_iff.mp proof
    obtain ⟨cert, _, described⟩ := (Option.any_eq_true ..).mp cert
    simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at described
    obtain ⟨erased, trueInput, trueKey⟩ := described
    rw [steps] at run
    cases run with
    | ret evaluated =>
      obtain ⟨r, ran, projected⟩ := ProjectedValue.site_sound found evaluated
      have inputRead : cert.val.input.read (bindParams f.params [input, key]) = some (.list original) := by
        rw [trueInput]
        simp only [Path.read, params, bindParams, List.lookup_cons, beq_self_eq_true, Option.bind_some]
        exact (projectNames (by simp [Path.names, Function.comp_def])).trans earlier
      have keyBound : (bindParams f.params [input, key]).lookup cert.val.key.root = some key := by
        simp [trueKey, params, bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm apart)]
      have exactEdit := cert.property _ _ _ (by simp [keyBound]) inputRead ran
      simp only [erased, ↓reduceIte] at exactEdit
      obtain ⟨n, keyRead, exactEdit⟩ := exactEdit
      have keyValue : key = .number n := by
        simp [Path.read, trueKey, params, bindParams, List.lookup_cons,
          beq_eq_false_iff_ne.mpr (Ne.symm apart), Path.names, Result.project] at keyRead
        exact keyRead
      exact ⟨n, keyValue, by simpa [List.isEmpty_iff.mp empty, Result.project, exactEdit] using projected⟩
  next => contradiction

private def continued (file : File) (field : Name) (ruleFor : FnDecl → Option Rule)
    (rule : Rule) (target : FnDecl) (saved : Name) : Bool :=
  match target.params with
  | [initial, _] =>
    (choiceOf? file initial.type.text saved.text).isNone &&
    RetainedRows.verifies file field ruleFor target { rule with input := initial.name.text }
  | _ => false

def verifies (file : File) (field : Name) (ruleFor : FnDecl → Option Rule)
    (f : FnDecl) (rule : Rule) (excluded : Path) : Bool :=
  match rule.before, f.steps, f.returnValue with
  | [before], [.bind saved _ (.call prep [.path source [], .path key keyParts])],
      .call next [.path forwarded [], _] =>
    source.text == rule.input && forwarded.text == saved.text &&
    decide (excluded = ⟨key.text, keyParts.map Name.text⟩) &&
    (file.fnNamed? prep.text).any (fun initial =>
      match initial.params with
      | [list, needle] =>
        (choiceOf? file list.type.text source.text).isNone &&
        (choiceOf? file needle.type.text key.text).isNone &&
        prepared file field (names before) initial
      | _ => false) &&
    (file.fnNamed? next.text).any (fun target => continued file field ruleFor rule target forwarded)
  | _, _, _ => false

theorem verifies_sound {file : File} {field : Name} {ruleFor : FnDecl → Option Rule}
    {f : FnDecl} {rule : Rule} {excluded : Path} {args : List Result} {input out : Result}
    {original : List Result} {before after : List Name}
    (inputPaths : rule.before = [before.map Name.text])
    (outputPaths : rule.after = [after.map Name.text])
    (checked : verifies file field ruleFor f rule excluded = true)
    (bound : (bindParams f.params args).lookup rule.input = some input)
    (earlier : input.project before = some (.list original))
    (keyBound : ((bindParams f.params args).lookup excluded.root).isSome = true)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text out) :
    ∃ n : Int, excluded.read (bindParams f.params args) = some (.number n) ∧
      RetainedRows.HasPrefix (original.filter fun row => !KeyedErasure.keyMatches field (.number n) row)
        (out.project after) := by
  unfold verifies at checked
  split at checked
  next before' saved savedType prep source key keyParts nextFn forwarded context paths steps returned =>
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at checked
    obtain ⟨sourceName, savedName, keyPath, preps, calls⟩ := checked
    obtain ⟨initial, initNamed, initOK⟩ := (Option.any_eq_true ..).mp preps
    obtain ⟨target, targetNamed, targetOK⟩ := (Option.any_eq_true ..).mp calls
    split at initOK
    next calendar needle initialParams =>
      simp only [Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none] at initOK
      obtain ⟨plainInput, plainKey, prepSafe⟩ := initOK
      unfold continued at targetOK
      split at targetOK
      next start contextParam targetParams =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at targetOK
        obtain ⟨plainSaved, repeated⟩ := targetOK
        rw [steps, returned] at run
        cases run with
        | bind preparedRun continuedRun =>
          rename_i preparedCalendar
          obtain ⟨oldInput, id, tx, tk, types, sourceRun, keyRun, initRun⟩ :=
            CompatibilityScan.callTwo initNamed preparedRun
          simp only [initialParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at types
          obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
          have sameInput := KeyedUniqueness.boundPath plainInput (sourceName.symm ▸ bound) sourceRun
          subst oldInput
          have aligned : before' = before.map Name.text := List.cons.inj (paths.symm.trans inputPaths) |>.1
          have beginning : input.project (names before') = some (.list original) :=
            (projectNames (by simp [names, Function.comp_def, aligned])).trans earlier
          obtain ⟨n, rfl, pruned⟩ := prepared_sound prepSafe beginning initRun
          have known : ((bindParams f.params args).lookup key.text).isSome = true := by
            simpa [keyPath] using keyBound
          obtain ⟨keyBase, keySeen⟩ := Option.isSome_iff_exists.mp known
          have erasedKey := RelationalGuards.read_bound_path plainKey keySeen keyRun
          have sameKey : excluded.read (bindParams f.params args) = some (.number n) := by
            rw [keyPath]
            simp only [Path.read, keySeen, Option.bind_some]
            exact (projectNames (by simp [Path.names, Function.comp_def])).trans erasedKey
          cases continuedRun with
          | ret continuedRun =>
            obtain ⟨seed, item, sx, si, types, seedRun, _, flowed⟩ :=
              CompatibilityScan.callTwo targetNamed continuedRun
            simp only [targetParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at types
            obtain ⟨rfl, rfl⟩ := And.intro types.1.symm types.2.symm
            have copied := KeyedUniqueness.boundPath (value := preparedCalendar) plainSaved (by simp [savedName]) seedRun
            subst seed
            have preserved : RetainedRows.HasPrefix
                (original.filter fun row => !KeyedErasure.keyMatches field (.number n) row)
                (out.project after) :=
              RetainedRows.verifies_sound (ruleFor := ruleFor) (rule := { rule with input := start.name.text }) inputPaths outputPaths repeated
                (by simp [targetParams]) (by simp [targetParams, bindParams])
                ((projectNames (by simp [names, Function.comp_def, aligned])).trans pruned) flowed
            exact ⟨n, sameKey, preserved⟩
      next => contradiction
    next => contradiction
  next => contradiction

end Buttermilk.Verification.FilteredPrefix
