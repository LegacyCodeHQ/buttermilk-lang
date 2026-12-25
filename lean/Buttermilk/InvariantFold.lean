import Buttermilk.Relations

/-! Transport a joint invariant of projected fields through immutable bindings,
calls, and fold accumulators. The domain-specific checker supplies the meaning
of its invariant and the primitive rules that establish it. -/

namespace Buttermilk.Verification.InvariantFold

open RelationalGuards (Path)

abbrev Fields := List (List String)

structure Rule where
  input : String
  before : Fields
  after : Fields
  deriving DecidableEq

abbrev Known := List (String × Fields)

def names (parts : List String) : List Name := parts.map fun n => ⟨n, ⟨0, 0⟩⟩

def read (value : Result) (paths : Fields) : List (Option Result) :=
  paths.map fun parts => value.project (names parts)

@[simp] theorem read_mapped (value : Result) (fields : List (List Name)) :
    read value (fields.map (·.map Name.text)) = fields.map value.project := by
  unfold read
  rw [List.map_map]
  apply List.map_congr_left
  intro field _
  exact projectNames (by simp [names, Function.comp_def])

def Holds (good : List (Option Result) → Prop) (known : Known) (env : Env) : Prop :=
  ∀ root parts, (root, parts) ∈ known → ∃ value, env.lookup root = some value ∧ good (read value parts)

private def below (parts : List Name) (paths : Fields) : Fields :=
  paths.map (parts.map Name.text ++ ·)

private def tails (field : String) : Fields → Option Fields
  | [] => some []
  | (head :: rest) :: more => if head == field then (tails field more).map (rest :: ·) else none
  | [] :: _ => none

private theorem read_below {base child : Result} {parts : List Name} {paths : Fields}
    (projected : base.project parts = some child) :
    read base (below parts paths) = read child paths := by
  unfold read below
  rw [List.map_map]
  apply List.map_congr_left
  intro path _
  simp only [Function.comp_apply]
  have normalize : base.project (names (parts.map Name.text ++ path)) =
      base.project (parts ++ names path) :=
    projectNames (by simp [names, Function.comp_def])
  rw [normalize, RelationalGuards.project_append _ projected]

private theorem read_field {fields : List (String × Result)} {child : Result}
    {field : String} {paths rest : Fields}
    (found : fields.lookup field = some child) (pathsMatch : tails field paths = some rest) :
    read (.parts fields) paths = read child rest := by
  induction paths generalizing rest with
  | nil => simp [tails] at pathsMatch; simp [pathsMatch, read]
  | cons head more ih =>
    cases head with
    | nil => simp [tails] at pathsMatch
    | cons part suffix =>
      unfold tails at pathsMatch
      split at pathsMatch <;> try contradiction
      rename_i same
      obtain ⟨suffixes, foundTails, exact⟩ := Option.map_eq_some_iff.mp pathsMatch
      subst rest
      simp only [read, List.map_cons]
      have headPath : (.parts fields : Result).project (names (part :: suffix)) =
          child.project (names suffix) := by simp [names, Result.project, beq_iff_eq.mp same, found]
      rw [headPath]
      exact congrArg (_ :: ·) (ih foundTails)

private def newBinding (name : Name) (proved : Option Fields) (known : Known) : Known :=
  (proved.toList.map (name.text, ·)) ++ known.filter (·.1 != name.text)

private theorem newBinding_sound {good : List (Option Result) → Prop} {known : Known} {env : Env}
    {name : Name} {proved : Option Fields} {value : Result} (prior : Holds good known env)
    (new : ∀ paths, proved = some paths → good (read value paths)) :
    Holds good (newBinding name proved known) ((name.text, value) :: env) := by
  intro root paths member
  simp only [newBinding, List.mem_append, List.mem_filter, bne_iff_ne] at member
  rcases member with fresh | ⟨old, apart⟩
  · obtain ⟨p, chosen, eq⟩ := List.mem_map.mp fresh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨value, by simp, new p (by simpa using chosen)⟩
  · obtain ⟨previous, lookup, safe⟩ := prior root paths old
    exact ⟨previous, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr apart, lookup], safe⟩

private def outputFor (file : File) (ruleFor : FnDecl → Option Rule) : Value → Option Fields
  | .call fn _ => (file.fnNamed? fn.text).bind ruleFor |>.map Rule.after
  | _ => none

/-- The base checker handles an individual update. The flow checker also
propagates checked guarantees through calls and repeated turns. -/
def checks (file : File) (ruleFor : FnDecl → Option Rule) (base : FnDecl → Rule → Bool) :
    Nat → Known → String → Fields → List Step → Value → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, known, type, paths, .bind name ty value :: rest, ret =>
    let output := (outputFor file ruleFor value).filter fun fields =>
      checks file ruleFor base fuel known ty.text fields [] value
    checks file ruleFor base fuel (newBinding name output known) type paths rest ret
  | _ + 1, _, _, _, _ :: _, _ => false
  | fuel + 1, known, type, paths, [], value =>
    match value with
    | .path name parts =>
      decide ((name.text, below parts paths) ∈ known) && (choiceOf? file type name.text).isNone
    | .parts written _ =>
      match paths with
      | (field :: _) :: _ =>
        (tails field paths).any fun suffixes =>
          (RelationalGuards.fieldSite ⟨field, ⟨0, 0⟩⟩ written (file.partTypes type)).any fun (child, ty) =>
            checks file ruleFor base fuel known ty suffixes [] child
      | _ => false
    | .call callee args =>
      (file.fnNamed? callee.text).any fun fn =>
        (ruleFor fn).any fun rule =>
          rule.after == paths &&
          (Relations.argumentFor rule.input fn.params (fn.params.map (·.type.text)) args).any fun (arg, ty) =>
            checks file ruleFor base fuel known ty rule.before [] arg &&
            (base fn rule || checks file ruleFor base fuel [(rule.input, rule.before)]
              fn.result.text rule.after fn.steps fn.returnValue)
    | .ifValue _ _ _ _ yes no _ =>
      checks file ruleFor base fuel known type paths (yes.steps.getD []) yes.result &&
      checks file ruleFor base fuel known type paths (no.steps.getD []) no.result
    | .matchValue _ [] arms _ =>
      arms.all fun arm => checks file ruleFor base fuel known type paths (arm.steps.getD []) arm.result
    | .forValue _ _ _ acc seed body _ =>
      checks file ruleFor base fuel known type paths [] seed &&
      checks file ruleFor base fuel [(acc.text, paths)] type paths (body.steps.getD []) body.result
    | _ => false

def ValidBase (file : File) (good : List (Option Result) → Prop)
    (ruleFor : FnDecl → Option Rule) (base : FnDecl → Rule → Bool) : Prop :=
  ∀ fn rule args result input, ruleFor fn = some rule → base fn rule = true →
    fn.params.length = args.length →
    (bindParams fn.params args).lookup rule.input = some input →
    good (read input rule.before) →
    SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result →
    good (read result rule.after)

private theorem argsLength {file : File} {env : Env} {xs : List Value} {ts : List String} {rs : List Result} :
    SourceEvaluatesArgs file true env xs ts rs → ts.length = rs.length
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ (argsLength tail)

private theorem single {good : List (Option Result) → Prop} {env : Env}
    {root : String} {paths : Fields} {value : Result}
    (lookup : env.lookup root = some value) (valid : good (read value paths)) :
    Holds good [(root, paths)] env := by
  intro addr fields found
  have same := List.mem_singleton.mp found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨value, lookup, valid⟩

theorem checks_sound {file : File} {good : List (Option Result) → Prop}
    {ruleFor : FnDecl → Option Rule} {base : FnDecl → Rule → Bool}
    {fuel : Nat} {known : Known} {type : String} {paths : Fields} {steps : List Step}
    {value : Value} {env : Env} {result : Result}
    (primitive : ValidBase file good ruleFor base)
    (held : Holds good known env)
    (checked : checks file ruleFor base fuel known type paths steps value = true)
    (run : SourceEvaluatesBody file true env steps value type result) :
    good (read result paths) := by
  induction fuel generalizing known type paths steps value env result with
  | zero => simp [checks] at checked
  | succ fuel ih =>
    cases run with
    | bind evaluated rest =>
      simp only [checks] at checked
      apply ih (newBinding_sound held ?_) checked rest
      intro found valid
      obtain ⟨_, certificate⟩ := Option.filter_eq_some_iff.mp valid
      exact ih held certificate (.ret evaluated)
    | ret ev =>
      simp only [checks] at checked
      split at checked
      next name parts =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at checked
        obtain ⟨current, lookup, valid⟩ := held _ _ checked.1
        have projected := RelationalGuards.read_bound_path checked.2 lookup ev
        rwa [read_below projected] at valid
      next fields pos =>
        cases paths with
        | nil => contradiction
        | cons first rest =>
          cases first with
          | nil => contradiction
          | cons head tail =>
            obtain ⟨suffixes, matchPaths, child⟩ := (Option.any_eq_true ..).mp checked
            obtain ⟨⟨written, ty⟩, found, proof⟩ := (Option.any_eq_true ..).mp child
            cases ev with
            | parts stored =>
              obtain ⟨part, seen, evaluated⟩ := RelationalGuards.fieldSite_sound stored found
              rw [read_field seen matchPaths]
              exact ih held proof (.ret evaluated)
      next callee args =>
        obtain ⟨fn, named, knownRule⟩ := (Option.any_eq_true ..).mp checked
        obtain ⟨rule, selected, call⟩ := (Option.any_eq_true ..).mp knownRule
        simp only [Bool.and_eq_true, beq_iff_eq] at call
        obtain ⟨⟨arg, ty⟩, argument, proof⟩ := (Option.any_eq_true ..).mp call.2
        cases ev with
        | call found evaluated body =>
          rw [named] at found
          cases found
          obtain ⟨input, inputBound, actual⟩ := Relations.argumentFor_sound evaluated argument
          have valid := ih held (Bool.and_eq_true_iff.mp proof).1 (.ret actual)
          rw [← call.1]
          have alternatives := (Bool.and_eq_true_iff.mp proof).2
          simp only [Bool.or_eq_true] at alternatives
          rcases alternatives with built | step
          · exact primitive fn rule _ _ _ selected built (by simpa using argsLength evaluated)
              inputBound valid body
          · exact ih (single inputBound valid) step body
      next op left right operand yes no pos =>
        simp only [Bool.and_eq_true] at checked
        cases ev with
        | ifValue _ _ _ branch =>
          split at branch
          · exact ih held checked.1 branch
          · exact ih held checked.2 branch
      next subject arms pos =>
        simp only [List.all_eq_true] at checked
        cases ev with
        | matchLocal _ _ arm branch =>
          exact ih held (checked _ (List.mem_of_find?_eq_some arm)) branch
        | matchGlobal _ _ _ _ arm branch =>
          exact ih held (checked _ (List.mem_of_find?_eq_some arm)) branch
      next item collection collectionType acc seed body pos =>
        simp only [Bool.and_eq_true] at checked
        cases ev with
        | forValue _ _ _ initial folded =>
          refine folded.keeps (holds := fun r => good (read r paths)) ?_ (ih held checked.1 (.ret initial))
          intro row state next valid one
          exact ih (single (by simp) valid) checked.2 one
      next => contradiction

def verifies (file : File) (ruleFor : FnDecl → Option Rule) (base : FnDecl → Rule → Bool)
    (f : FnDecl) (rule : Rule) : Bool :=
  checks file ruleFor base 64 [(rule.input, rule.before)] f.result.text rule.after f.steps f.returnValue

theorem verifies_sound {file : File} {good : List (Option Result) → Prop}
    {ruleFor : FnDecl → Option Rule} {base : FnDecl → Rule → Bool} {fn : FnDecl} {rule : Rule}
    {args : List Result} {result input : Result}
    (primitive : ValidBase file good ruleFor base)
    (verified : verifies file ruleFor base fn rule = true)
    (lookup : (bindParams fn.params args).lookup rule.input = some input)
    (valid : good (read input rule.before))
    (run : SourceEvaluatesBody file true (bindParams fn.params args) fn.steps fn.returnValue fn.result.text result) :
    good (read result rule.after) :=
  checks_sound primitive (single lookup valid) verified run

end Buttermilk.Verification.InvariantFold
