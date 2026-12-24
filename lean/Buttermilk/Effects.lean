import Buttermilk.EntryReturnFields
import Buttermilk.EntryTextGuards
import Buttermilk.PlatformCallLimits
import Buttermilk.ReplyHandoffs
import Buttermilk.VerificationCheck

/-! Entry point contracts refer to a source run's ordered platform calls.
The checker follows known input tags through projections and checks every
remaining arm. A post-command observation needs the platform's promise. -/
namespace Buttermilk.Verification.Effects

open Source

structure Fact where
  root : String
  path : List String
  tag : String

private def factsFor (file : File) (f : FnDecl) (head : Name) (parts : List Name)
    (v : Value) : Option (List Fact) := do
  let p ← f.params.find? (·.name.text == head.text)
  let ty ← followParts file p.type.text parts
  let path := parts.map (·.text)
  match v with
  | .path tag [] =>
    let _ ← choiceOf? file ty tag.text
    return [⟨head.text, path, tag.text⟩]
  | .tag tag [(field, .path inner [])] =>
    let choice ← choiceOf? file ty tag.text
    let part ← choice.parts.find? (·.name.text == field.text)
    let _ ← choiceOf? file part.type.text inner.text
    return [⟨head.text, path, tag.text⟩, ⟨head.text, path ++ [field.text], inner.text⟩]
  | _ => none

abbrev Known := String → List String → Option String

def known (facts : List Fact) : Known := fun root path =>
  (facts.find? fun fact => fact.root == root && fact.path == path).map (·.tag)

/-- A guard selects a run by the tags found in its input values. -/
def Matches (k : Known) (env : Source.Env) : Prop :=
  ∀ (name : String) (path : List Name) (tag : String),
    k name (path.map (·.text)) = some tag →
    ∃ r fields, env.lookup name = some r ∧ r.project path = some (.tag tag fields)

structure GuardFacts where
  tags : List Fact := []
  text : List EntryTextGuards.Fact := []

/-- An entry claim applies to runs that match the selected tags and text comparisons. -/
def GuardFacts.holds (facts : GuardFacts) (env : Env) : Prop :=
  Matches (known facts.tags) env ∧ EntryTextGuards.Models facts.text env

private def guards (file : File) (f : FnDecl) : Condition → GuardFacts → Option GuardFacts
  | .both a b, facts => do
    let left ← guards file f a facts
    guards file f b left
  | condition, facts => do
    let tags := match condition with
      | .compare (.path head parts) .eq rhs => factsFor file f head parts rhs
      | _ => none
    if let some tags := tags then
      guard (!facts.tags.any fun l => tags.any fun r => l.root == r.root)
      return { facts with tags := facts.tags ++ tags }
    else
      let comparison ← EntryTextGuards.factFor file f (known facts.tags) condition
      return { facts with text := facts.text ++ [comparison] }

private structure Scope where
  tags : Known
  text : List EntryTextGuards.Fact

private def Scope.matches (k : Scope) (env : Env) : Prop :=
  Matches k.tags env ∧ EntryTextGuards.Models k.text env

private def extend (k : Known) (name : String) (v : Option Value) : Known := fun root path =>
  if root == name then
    match v with
    | some (.path head parts) => k head.text (parts.map (·.text) ++ path)
    | _ => none
  else k root path

private theorem project_append {r a : Result} {parts : List Name} (tail : List Name)
    (h : r.project parts = some a) : r.project (parts ++ tail) = a.project tail := by
  induction parts generalizing r with
  | nil => simp [Result.project] at h; subst r; rfl
  | cons p ps ih =>
    cases r <;> simp only [List.cons_append, Result.project] at h ⊢ <;> try contradiction
    all_goals
      repeat' split at h <;> simp_all only [↓reduceIte] <;> try contradiction
      all_goals first | rfl | apply ih; assumption

private theorem readKnown {file : File} {answers : List Answer} {env : Source.Env} {depth : Nat}
    {v : Result} {head : Name} {k : Known} (ok : Matches k env)
    (read : ReadName file answers depth env head v) {tag : String} (parts : List Name)
    (fact : k head.text (parts.map (·.text)) = some tag) :
    ∃ fields, v.project parts = some (.tag tag fields) := by
  obtain ⟨r, fields, lookup, h⟩ := ok _ _ _ fact
  cases read with
  | «local» found => rw [found] at lookup; cases lookup; exact ⟨_, h⟩
  | «global» missing _ _ => rw [missing] at lookup; contradiction

private theorem extend_sound {file : File} {answers : List Answer} {env : Source.Env} {depth : Nat}
    {v : Result} {name : String} {k : Known} {value : Option Value}
    (ok : Matches k env)
    (bound : ∀ head parts, value = some (.path head parts) →
      ∃ r, ReadName file answers depth env head r ∧ r.project parts = some v) :
    Matches (extend k name value) ((name,v) :: env) := by
  intro root path tag fact
  unfold extend at fact
  split at fact
  · rename_i same
    split at fact <;> try contradiction
    rename_i head parts
    obtain ⟨r, read, proj⟩ := bound head parts rfl
    obtain ⟨fields, h⟩ := readKnown ok read (tag := tag) (parts ++ path) (by simpa using fact)
    exact ⟨v, fields, by simp [List.lookup_cons, same], by rwa [project_append path proj] at h⟩
  · obtain ⟨r, fields, h, proj⟩ := ok _ _ _ fact
    exact ⟨r, fields, by simp [List.lookup_cons, *], proj⟩

private def pathOnly : Value → Bool
  | .path .. => true
  | _ => false

-- Pure helper bodies emit no calls in RunValue.call. Arguments are
-- evaluated separately, so they must be checked as well.
private def quiet : Value → Bool
  | .path .. | .decimal .. | .number .. | .text .. => true
  | .call _ args => args.all pathOnly
  | .tag _ fs | .parts fs _ => fs.all (fun f => pathOnly f.2)
  | _ => false

private theorem pathQuiet {file answers depth env v ty calls r}
    (h : pathOnly v = true) (run : RunValue file answers depth env v ty calls r) :
    calls = [] := by
  cases run <;> first | rfl | contradiction

private theorem argsQuiet {file answers depth env vs ts calls rs}
    (h : vs.all pathOnly = true) (run : RunArgs file answers depth env vs ts calls rs) :
    calls = [] := by
  cases run with
  | nil => rfl
  | cons head tail =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [pathQuiet h.1 head, argsQuiet h.2 tail]; rfl
termination_by vs.length

private theorem fieldsQuiet {file answers depth env fs ts calls rs}
    (h : fs.all (fun f : Name × Value => pathOnly f.2) = true)
    (run : RunFields file answers depth env fs ts calls rs) : calls = [] := by
  cases run with
  | nil => rfl
  | cons head tail =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [pathQuiet h.1 head, fieldsQuiet h.2 tail]; rfl
termination_by fs.length

private theorem quiet_sound {file answers depth env v ty calls r}
    (h : quiet v = true) (run : RunValue file answers depth env v ty calls r) :
    calls = [] := by
  cases run with
  | call _ args _ => exact argsQuiet h args
  | parts fields | tag fields => exact fieldsQuiet h fields
  | _ => first | rfl | contradiction

structure Observation where
  comparison : Comparison
  tag : String

private def declared (file : File) (ty platform command query : String) (obs : Observation) : Bool :=
  match file.contractNamed? platform with
  | none => false
  | some c =>
    match c.opNamed? command, c.opNamed? query with
    | some cmd, some ask =>
      cmd.params.isEmpty && cmd.result.text == "unit" && ask.params.isEmpty &&
      ask.result.text == ty && cmd.promises.any fun promise =>
        match promise.holds with
        | .compare (.call name []) cmp (.path tag []) =>
          name.text == query && decide (cmp = obs.comparison) && tag.text == obs.tag
        | _ => false
    | _, _ => false

def Observation.holds (obs : Observation) (r : Result) : Prop :=
  match obs.comparison with
  | .eq => r = .tag obs.tag []
  | .ne => r ≠ .tag obs.tag []
  | _ => False

/-- The platform assumption is about the observed answer immediately after
the declared command. It does not constrain earlier or unrelated queries. -/
def Honors (file : File) (answers : List Answer) (calls : List Call) : Prop :=
  ∀ (ty platform cmd query : String) (obs : Observation) (answer : Result),
    declared file ty platform cmd query obs = true →
    calls = [⟨platform, cmd, []⟩, ⟨platform, query, []⟩] →
    answers.find? (·.call == ⟨platform, query, []⟩) = some ⟨⟨platform, query, []⟩, answer⟩ →
    obs.holds answer

private def literalObservation (file : File) (ty : String) (obs : Observation) :
    List Step → Value → Bool
  | [], .path name [] =>
    (choiceOf? file ty name.text).isSome &&
      match obs.comparison with
      | .eq => name.text == obs.tag
      | .ne => name.text != obs.tag
      | _ => false
  | _, _ => false

private theorem literalObservation_sound {file answers depth env steps v ty calls r obs}
    (ok : literalObservation file ty obs steps v = true)
    (run : RunBody file answers depth env steps v ty calls r) : obs.holds r := by
  unfold literalObservation at ok
  split at ok <;> try contradiction
  rename_i name _
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at ok
  cases run with
  | ret value =>
    cases value with
    | tagAlone found =>
      cases h : obs.comparison <;> simp_all [Observation.holds, beq_iff_eq, bne_iff_ne]
    | path missing _ _ =>
      obtain ⟨declared, known⟩ := ok.1
      rw [missing rfl] at known
      contradiction

private def observes (file : File) (ty : String) (obs : Observation) : List Step → Value → Bool
  | [.call p cmd [], .ask name t q query []], .path returned [] =>
    p.text == q.text && name.text == returned.text && t.text == ty &&
    (choiceOf? file ty returned.text).isNone &&
    declared file ty p.text cmd.text query.text obs
  | _, _ => false

private theorem observes_sound {file answers depth env steps v ty calls r obs}
    (ok : observes file ty obs steps v = true)
    (run : RunBody file answers depth env steps v ty calls r)
    (honors : Honors file answers calls) : obs.holds r := by
  unfold observes at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨platform, name⟩, _⟩, noTag⟩, promised⟩ := ok
  cases run with
  | call args tail =>
    cases args
    cases tail with
    | ask _ args answer tail =>
      cases args
      cases tail with
      | ret value =>
        cases value with
        | tagAlone tag => rw [noTag] at tag; contradiction
        | path _ read projection =>
          cases read with
          | «local» found =>
            simp [name] at found
            simp [Result.project] at projection
            subst_vars
            rw [← platform] at answer
            exact honors _ _ _ _ _ _ promised (by simp [platform]) answer
          | «global» missing _ _ => simp [name] at missing

inductive PathGoal where
  | count (counter : Counter) (seen : Nat)
  | observe (obs : Observation)
  | construct (expected : EntryReturnFields.Goal)

private def PathGoal.keeps (g : PathGoal) (name : String) : Bool :=
  match g with
  | .construct expected => expected.keeps name
  | _ => true

def PathGoal.holds (g : PathGoal) (file : File) (answers : List Answer) (env : Env) (calls : List Call) (r : Result) : Prop :=
  match g with
  | .count c seen => seen + c.count calls = c.expected
  | .observe obs => Honors file answers calls → obs.holds r
  | .construct expected => ∀ value, expected.expected env = some value → r = value

private theorem PathGoal.holds_unbind {g : PathGoal} {file answers env calls r name value}
    (keeps : g.keeps name = true) (holds : g.holds file answers ((name, value) :: env) calls r) :
    g.holds file answers env calls r := by
  cases g with
  | count _ _ => exact holds
  | observe _ => exact holds
  | construct expected =>
    simp only [PathGoal.holds, EntryReturnFields.Goal.expected_bind keeps] at holds
    exact holds

private def compatible (k : Known) (subject tag : Name) : Bool :=
  (k subject.text []).all (· == tag.text)

private def check (file : File) (ty : String) : Nat → PathGoal → Scope → List Step → Value → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, goal, k, [], .matchValue subject _ arms _ =>
    arms.all fun arm => !compatible k.tags subject arm.tag ||
      check file ty fuel goal k (arm.steps.getD []) arm.result
  | fuel + 1, goal, k, [], .ifValue op left right operandType yes no _ =>
    let decision := EntryTextGuards.decideBranch file k.text operandType op.op left right
    pathOnly left && pathOnly right &&
      (decision == some false || check file ty fuel goal k (yes.steps.getD []) yes.result) &&
      (decision == some true || check file ty fuel goal k (no.steps.getD []) no.result)
  | _ + 1, .count c seen, _, [], v => quiet v && seen == c.expected
  | fuel + 1, goal, k, .bind name t value :: steps, ret =>
    quiet value && (match value with
      | .path head [] => (choiceOf? file t.text head.text).isNone
      | _ => true) && goal.keeps name.text &&
      check file ty fuel goal ⟨extend k.tags name.text (some value), EntryTextGuards.forget k.text name.text⟩ steps ret
  | fuel + 1, .count c seen, k, .call p op _ :: steps, ret =>
    check file ty fuel (.count c (seen + c.hit p.text op.text)) k steps ret
  | fuel + 1, .count c seen, k, .ask name _ p op _ :: steps, ret =>
    check file ty fuel (.count c (seen + c.hit p.text op.text)) ⟨extend k.tags name.text none, EntryTextGuards.forget k.text name.text⟩ steps ret
  | _ + 1, .observe obs, _, steps, ret =>
    literalObservation file ty obs steps ret || observes file ty obs steps ret
  | _ + 1, .construct expected, _, [], ret => expected.check file ty ret
  | _ + 1, .construct _, _, _, _ => false

private theorem compatible_sound {file answers depth env subject tag fields k}
    {arms : List (MatchArm Value)} {arm : MatchArm Value}
    (ok : Matches k env)
    (read : ReadName file answers depth env subject (.tag tag fields))
    (selected : arms.find? (fun a => a.tag.text == tag) = some arm) :
    compatible k subject arm.tag = true := by
  unfold compatible
  cases e : k subject.text [] with
  | none => rfl
  | some t =>
    obtain ⟨_, h⟩ := readKnown ok read (tag := t) [] e
    simp [Result.project] at h
    have found := List.find?_some selected
    have eq : arm.tag.text = tag := by simpa using found
    simp [eq, h.1]

private theorem check_sound {file answers depth env steps v ty calls r k goal fuel}
    (ok : check file ty fuel goal k steps v = true) (matchesEnv : k.matches env)
    (run : RunBody file answers depth env steps v ty calls r) :
    goal.holds file answers env calls r := by
  induction fuel generalizing env steps v calls r k goal with
  | zero => contradiction
  | succ fuel ih =>
    cases run with
    | ret value =>
      unfold check at ok
      split at ok <;> try contradiction
      · rename_i sameFuel _
        injection sameFuel
        subst_vars
        cases value with
        | matchValue read selected branch =>
          have passed := List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some selected)
          simp only [compatible_sound matchesEnv.1 read selected, Bool.not_true, Bool.false_or] at passed
          exact ih passed matchesEnv branch
      · rename_i sameFuel _
        injection sameFuel
        subst_vars
        cases value with
        | ifValue left right branch =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
          rw [pathQuiet ok.1.1.1 left, pathQuiet ok.1.1.2 right, List.nil_append, List.nil_append]
          split at branch
          · rename_i taken
            rcases ok.1.2 with skipped | passed
            · have rejected := EntryTextGuards.decideBranch_sound matchesEnv.2 skipped left right
              simp_all
            · exact ih passed matchesEnv branch
          · rename_i untaken
            rcases ok.2 with skipped | passed
            · have selected := EntryTextGuards.decideBranch_sound matchesEnv.2 skipped left right
              contradiction
            · exact ih passed matchesEnv branch
      · simp only [Bool.and_eq_true, beq_iff_eq] at ok
        rw [quiet_sound ok.1 value]
        simp [PathGoal.holds, Counter.count, ok.2]
      · intro _
        exact literalObservation_sound (by simpa [observes] using ok) (.ret value)
      · exact fun _ read => EntryReturnFields.Goal.check_sound ok read value
    | bind _ value tail =>
      simp only [check, Bool.and_eq_true] at ok
      rw [quiet_sound ok.1.1.1 value, List.nil_append]
      refine PathGoal.holds_unbind ok.1.2 (ih ok.2 ⟨extend_sound (file := file) (answers := answers) (depth := depth) matchesEnv.1 ?_,
        EntryTextGuards.forget_sound matchesEnv.2 _ _⟩ tail)
      intro head parts eq
      cases eq
      cases value with
      | tagAlone tag => simp [tag] at ok
      | path _ read proj => exact ⟨_, read, proj⟩
    | call args tail =>
      cases goal with
      | count c seen =>
        simp only [check] at ok
        have recStep := ih ok matchesEnv tail
        simpa only [PathGoal.holds, Counter.count, Nat.add_assoc] using recStep
      | observe obs =>
        exact observes_sound (by simpa only [check, literalObservation, Bool.false_or] using ok) (.call args tail)
      | construct expected => contradiction
    | ask valid args answer tail =>
      cases goal with
      | count c seen =>
        simp only [check] at ok
        have recStep := ih ok ⟨extend_sound (file := file) (answers := answers) (depth := depth)
          matchesEnv.1 (value := none) (by intros; contradiction), EntryTextGuards.forget_sound matchesEnv.2 _ _⟩ tail
        simpa only [PathGoal.holds, Counter.count, Nat.add_assoc] using recStep
      | observe obs | construct _ => contradiction

inductive Goal where
  | path (goal : PathGoal)
  | atMost (counter : Counter)
  | budget (counter : Counter) (input : String)
  | handoff (rule : ReplyHandoffs.Rule)

def Goal.holds (g : Goal) (file : File) (answers : List Answer) (input : Env)
    (calls : List Call) (r : Result) : Prop :=
  match g with
  | .path (.construct expected) => expected.expected input = some r
  | .path goal => goal.holds file answers input calls r
  | .atMost c => c.count calls ≤ c.expected
  | .budget c name => ∃ n, input.lookup name = some (.number n) ∧ (c.count calls : Int) ≤ n
  | .handoff rule => ReplyHandoffs.Holds rule answers calls r

private def counterFor (file : File) (f : FnDecl) (platform : Name) (parts : List Name)
    (n : Nat) : Option Counter := do
  guard (f.needs.any (·.text == platform.text))
  let contract ← file.contractNamed? platform.text
  match parts with
  | [] => return ⟨platform.text, none, n⟩
  | [op] =>
    let _ ← contract.opNamed? op.text
    return ⟨platform.text, some op.text, n⟩
  | _ => none

private def goalFor (file : File) (f : FnDecl) : Condition → Option Goal
  | .compare (.call name [.path p parts]) cmp (.number digits _) => do
    guard (name.text == "calls")
    let n ← digits.toNat?
    let counter ← counterFor file f p parts n
    match cmp with
    | .eq => return .path (.count counter 0)
    | .le => return .atMost counter
    | _ => none
  | .compare (.call name [.path p parts]) .le (.path input []) => do
    guard (name.text == "calls" && budgetAllowed file f.params input.text)
    return .budget (← counterFor file f p parts 0) input.text
  | .compare (.path result []) cmp (.path tag []) => do
    guard (result.text == "result" && (decide (cmp = .eq) || decide (cmp = .ne)))
    guard (!f.params.any (·.name.text == tag.text))
    let choice ← choiceOf? file f.result.text tag.text
    guard choice.parts.isEmpty
    return .path (.observe ⟨cmp, tag.text⟩)
  | condition => (EntryReturnFields.goalFor file f condition).map (.path ∘ .construct)

def contract (file : File) (f : FnDecl) (c : Claim) : Option (GuardFacts × Goal) := do
  guard c.each.isNone
  if let some rule := ReplyHandoffs.fromClaim file f c then
    return ({}, .handoff rule)
  let facts ← match c.given with
    | some condition => guards file f condition {}
    | none => some {}
  return (facts, ← goalFor file f c.holds)

private def passes (file : File) (f : FnDecl) (facts : GuardFacts) : Goal → Bool
  | .path (.construct expected) => expected.ready f &&
      check file f.result.text 256 (.construct expected) ⟨known facts.tags, facts.text⟩ f.steps f.returnValue
  | .path goal => check file f.result.text 256 goal ⟨known facts.tags, facts.text⟩ f.steps f.returnValue
  | .atMost counter => withinBound file f counter
  | .budget counter name => budgetAllowed file f.params name && withinBudget file f counter name
  | .handoff rule => ReplyHandoffs.passes file f rule

/-- The path and upper-bound checks both reject exhausted checking budgets. -/
def outcome (file : File) (f : FnDecl) (c : Claim) : Outcome :=
  match contract file f c with
  | none => .failed {
    id := .K2, position := c.keyword, found := .text "ensures"
    message := s!"invalid platform guarantee for `{f.name.text}`"
    fix := "name a declared platform operation and check the types and choice tags used in the guarantee" }
  | some (facts, goal) =>
    if passes file f facts goal then
      .proved { lo := none, hi := none }
    else .failed {
      id := .K5, position := c.keyword, found := .text "ensures"
      message := s!"cannot prove this platform guarantee of `{f.name.text}`"
      fix := match goal with
        | .atMost _ | .budget .. => "check the call count of each branch and use collections with a known size in for expressions"
        | .path _ => "check each matching path's call count or return the query immediately after the command that promises it"
        | .handoff _ => "check how the reply determines the remaining calls and result through the for accumulator" }

private theorem argumentArity {file params args} (shapes : ShapeArgs file args params) :
    params.length = args.length := by
  induction shapes <;> simp [*]

theorem outcome_sound {file : File} {f : FnDecl} {c : Claim} {facts goal}
    (accepted : (outcome file f c).error? = none)
    (parsed : contract file f c = some (facts, goal))
    (valid : Buttermilk.check file = []) (named : file.fnNamed? f.name.text = some f)
    {answers depth args calls r} (shapes : ShapeArgs file args f.params)
    (guarded : facts.holds (bindParams f.params args))
    (run : RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    goal.holds file answers (bindParams f.params args) calls r := by
  simp only [outcome, parsed] at accepted
  split at accepted
  · rename_i ok
    cases goal with
    | path goal =>
      cases goal with
      | count _ _ => exact check_sound ok guarded run
      | observe _ => exact check_sound ok guarded run
      | construct expected =>
        simp only [passes, Bool.and_eq_true] at ok
        obtain ⟨value, read⟩ := Option.isSome_iff_exists.mp (expected.expected_ready ok.1 shapes)
        have equal : r = value := check_sound ok.2 guarded run value read
        simpa [Goal.holds, equal] using read
    | atMost c => exact withinBound_sound ok shapes run
    | budget c name =>
      have both : budgetAllowed file f.params name = true ∧ withinBudget file f c name = true := by
        simpa only [passes, Bool.and_eq_true] using ok
      obtain ⟨allowed, within⟩ := both
      obtain ⟨n, read, nonnegative⟩ := budgetAllowed_sound allowed shapes
      have bound := withinBudget_sound within shapes read run
      exact ⟨n, read, by omega⟩
    | handoff rule => exact ReplyHandoffs.passes_sound ok valid named (argumentArity shapes) run
  · contradiction

end Buttermilk.Verification.Effects
