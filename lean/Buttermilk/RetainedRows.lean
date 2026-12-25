import Buttermilk.KeyedListEdit
import Buttermilk.InvariantFold

/-! Track the retained prefix of a list through source that copies or appends to it. -/

namespace Buttermilk.Verification.RetainedRows

open RelationalGuards (Path Path.read Path.names)

abbrev Env := List (String × Result)

structure Scope where
  locals : List String
  tracked : List Path

def HasPrefix (original : List Result) (v : Option Result) : Prop :=
  ∃ tail, v = some (.list (original ++ tail))

structure Holds (original : List Result) (scope : Scope) (env : Env) : Prop where
  locals : ∀ name ∈ scope.locals, (env.lookup name).isSome = true
  tracked : ∀ path ∈ scope.tracked, path.root ∈ scope.locals ∧ HasPrefix original (path.read env)

private def path (name : Name) (parts : List Name) : Path :=
  ⟨name.text, parts.map Name.text⟩

private def observed (file : File) (field : Name) (scope : Scope) :
    (paths : List Name) → (type : String) → (value : Value) → Bool
  | [], type, value =>
    match value with
    | .path root parts =>
      (choiceOf? file type root.text).isNone && scope.tracked.contains (path root parts)
    | _ =>
      (KeyedListEdit.certifyExact file field type value).any fun effect =>
        !effect.val.erased && scope.locals.contains effect.val.key.root &&
        scope.tracked.contains effect.val.input
  | next :: rest, type, value =>
    match value with
    | .path root parts =>
      (choiceOf? file type root.text).isNone && scope.tracked.contains (path root (parts ++ next :: rest))
    | .parts fields _ =>
      (RelationalGuards.fieldSite next fields (file.partTypes type)).any fun (child, ty) =>
        observed file field scope rest ty child
    | _ => false

private theorem observed_sound {file : File} {field : Name} {scope : Scope} {env : Env}
    {original : List Result} (held : Holds original scope env) :
    ∀ {paths type value r}, observed file field scope paths type value = true →
    SourceEvaluates file true env value type r → HasPrefix original (r.project paths) := by
  intro paths
  induction paths with
  | nil =>
    intro type value r checked run
    simp only [observed] at checked
    split at checked
    next root parts =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
        List.contains_eq_mem, decide_eq_true_eq] at checked
      obtain ⟨_, tail, read⟩ := held.tracked _ checked.2
      exact ⟨tail, RelationalGuards.read_evaluated_path checked.1 (by simpa [path] using read) run⟩
    next =>
      obtain ⟨effect, _, valid⟩ := (Option.any_eq_true ..).mp checked
      simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_true_eq] at valid
      obtain ⟨_, tail, read⟩ := held.tracked _ valid.2.2
      have edit := effect.property env r (original ++ tail) (held.locals _ valid.2.1) read run
      simp only [valid.1, Bool.false_eq_true, ↓reduceIte] at edit
      obtain ⟨row, _, old | added⟩ := edit
      · exact ⟨tail, by simp [Result.project, old]⟩
      · exact ⟨tail ++ [row], by simp [Result.project, added, appendItem, List.append_assoc]⟩
  | cons next rest ih =>
    intro type value r checked run
    simp only [observed] at checked
    split at checked
    next root parts =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.contains_eq_mem,
        decide_eq_true_eq] at checked
      obtain ⟨_, tail, read⟩ := held.tracked _ checked.2
      exact ⟨tail, RelationalGuards.read_evaluated_path checked.1 (by simpa [path] using read) run⟩
    next fields pos =>
      obtain ⟨⟨child, ty⟩, found, ok⟩ := (Option.any_eq_true ..).mp checked
      cases run with
      | parts evaluated =>
        obtain ⟨part, read, eval⟩ := RelationalGuards.fieldSite_sound evaluated found
        have prefixKept := ih ok eval
        simpa [Result.project, read] using prefixKept
    next => contradiction

private def updated (file : File) (field : Name) (scope : Scope) (name ty : Name) (value : Value) : Scope :=
  ⟨name.text :: scope.locals,
    if observed file field scope [] ty.text value then path name [] :: scope.tracked else scope.tracked⟩

private theorem update_sound {file : File} {field : Name} {scope : Scope} {env : Env}
    {original : List Result} {name ty : Name} {value : Value} {r : Result}
    (held : Holds original scope env) (fresh : name.text ∉ scope.locals)
    (run : SourceEvaluates file true env value ty.text r) :
    Holds original (updated file field scope name ty value) ((name.text, r) :: env) := by
  constructor
  · intro root member
    rcases List.mem_cons.mp member with rfl | old
    · simp
    · have apart : root ≠ name.text := fun equal => fresh (equal ▸ old)
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using held.locals _ old
  · have unchanged (p : Path) (old : p ∈ scope.tracked) :
        p.root ∈ (updated file field scope name ty value).locals ∧
          HasPrefix original (p.read ((name.text, r) :: env)) := by
      obtain ⟨bound, retained⟩ := held.tracked p old
      have apart : p.root ≠ name.text := fun equal => fresh (equal ▸ bound)
      exact ⟨List.mem_cons_of_mem _ bound,
        by simpa [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using retained⟩
    intro p member
    change p ∈ (if observed file field scope [] ty.text value then path name [] :: scope.tracked else scope.tracked) at member
    split at member
    · rename_i checked
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨by simp [path, updated],
          by simpa [path, Path.read, Path.names] using observed_sound held checked run⟩
      · exact unchanged p old
    · exact unchanged p member

def checks (file : File) (field : Name) (output : List Name) :
    Nat → Scope → String → List Step → Value → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, scope, type, .bind name ty value :: rest, ret =>
    !scope.locals.contains name.text &&
      checks file field output fuel (updated file field scope name ty value) type rest ret
  | _ + 1, _, _, _ :: _, _ => false
  | fuel + 1, scope, type, [], ret =>
    match ret with
    | .ifValue _ _ _ _ yes no _ =>
      checks file field output fuel scope type (yes.steps.getD []) yes.result &&
      checks file field output fuel scope type (no.steps.getD []) no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm => checks file field output fuel scope type (arm.steps.getD []) arm.result
    | _ => observed file field scope output type ret

theorem checks_sound {file : File} {field : Name} {output : List Name}
    {scope : Scope} {original : List Result} {env : Env}
    {fuel : Nat} {type : String} {steps : List Step} {value : Value} {out : Result}
    (held : Holds original scope env) (checked : checks file field output fuel scope type steps value = true)
    (run : SourceEvaluatesBody file true env steps value type out) :
    HasPrefix original (out.project output) := by
  induction fuel generalizing scope env type steps value out with
  | zero => simp [checks] at checked
  | succ fuel ih =>
    cases run with
    | bind valueRun rest =>
      simp only [checks, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at checked
      exact ih (update_sound held checked.1 valueRun) checked.2 rest
    | ret evaluated =>
      simp only [checks] at checked
      split at checked
      next op a b ty yes no pos =>
        simp only [Bool.and_eq_true] at checked
        cases evaluated with
        | ifValue _ _ _ branch =>
          split at branch
          · exact ih held checked.1 branch
          · exact ih held checked.2 branch
      next subj arms pos =>
        simp only [List.all_eq_true] at checked
        cases evaluated with
        | matchLocal _ _ arm branch =>
          exact ih held (checked _ (List.mem_of_find?_eq_some arm)) branch
        | matchGlobal _ _ _ _ arm branch =>
          exact ih held (checked _ (List.mem_of_find?_eq_some arm)) branch
      next => exact observed_sound held checked evaluated

open InvariantFold (Rule names)

def turn (file : File) (field : Name) (f : FnDecl) (rule : Rule) : Bool :=
  match rule.before, rule.after with
  | [before], [after] =>
    let locals := f.params.map (·.name.text)
    locals.contains rule.input &&
      checks file field (names after) 64 ⟨locals, [⟨rule.input, before⟩]⟩ f.result.text f.steps f.returnValue
  | _, _ => false

private def invariant (original : List Result) : List (Option Result) → Prop
  | [value] => HasPrefix original value
  | _ => False

private theorem localsBound {params : List ParamDecl} {args : List Result}
    (arity : params.length = args.length) :
    ∀ root ∈ params.map (·.name.text), ((bindParams params args).lookup root).isSome = true := by
  induction params generalizing args with
  | nil => simp
  | cons param rest ih =>
    cases args with
    | nil => simp at arity
    | cons a args =>
      intro root member
      simp only [List.length_cons, Nat.succ.injEq] at arity
      simp only [List.map_cons, List.mem_cons] at member
      by_cases eq : root = param.name.text
      · simp [eq, bindParams]
      · simpa [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using ih arity root (member.resolve_left eq)

private theorem turn_sound {file : File} {field : Name} {original : List Result}
    {f : FnDecl} {rule : Rule} {args : List Result} {input result : Result}
    (checked : turn file field f rule = true) (arity : f.params.length = args.length)
    (bound : (bindParams f.params args).lookup rule.input = some input)
    (kept : invariant original (InvariantFold.read input rule.before))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text result) :
    invariant original (InvariantFold.read result rule.after) := by
  unfold turn at checked
  split at checked
  next before after beforeShape afterShape =>
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at checked
    rw [beforeShape] at kept
    have held : Holds original
        ⟨f.params.map (·.name.text), [⟨rule.input, before⟩]⟩ (bindParams f.params args) := by
      refine ⟨localsBound arity, ?_⟩
      intro p member
      change p ∈ [⟨rule.input, before⟩] at member
      rcases List.mem_singleton.mp member with rfl
      exact ⟨checked.1, by simpa [Path.read, Path.names, names, bound, invariant, InvariantFold.read] using kept⟩
    have projected := checks_sound held checked.2 run
    simpa [invariant, InvariantFold.read, afterShape] using projected
  next => contradiction

def verifies (file : File) (field : Name) (ruleFor : FnDecl → Option Rule) (f : FnDecl) (rule : Rule) : Bool :=
  turn file field f rule || InvariantFold.verifies file ruleFor (turn file field) f rule

theorem verifies_sound {file : File} {field : Name} {ruleFor : FnDecl → Option Rule}
    {f : FnDecl} {rule : Rule} {args : List Result} {input output : Result}
    {original : List Result} {before after : List Name}
    (inputPaths : rule.before = [before.map Name.text])
    (outputPaths : rule.after = [after.map Name.text])
    (checked : verifies file field ruleFor f rule = true) (arity : f.params.length = args.length)
    (bound : (bindParams f.params args).lookup rule.input = some input)
    (earlier : input.project before = some (.list original))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text output) :
    HasPrefix original (output.project after) := by
  have seed : invariant original (InvariantFold.read input rule.before) := by
    rw [inputPaths, ← List.map_singleton, InvariantFold.read_mapped]
    exact ⟨[], by simp [earlier]⟩
  have kept : invariant original (InvariantFold.read output rule.after) := by
    simp only [verifies, Bool.or_eq_true] at checked
    rcases checked with direct | flow
    · exact turn_sound direct arity bound seed run
    · exact InvariantFold.verifies_sound (fun _ _ _ _ _ _ leaf arity input kept run =>
          turn_sound leaf arity input kept run) flow bound seed run
  rw [outputPaths, ← List.map_singleton, InvariantFold.read_mapped] at kept
  exact kept

end Buttermilk.Verification.RetainedRows
