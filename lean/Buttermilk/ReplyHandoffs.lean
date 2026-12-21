import Buttermilk.ReplyFlow
import Buttermilk.CallBound
import Buttermilk.MatchLower

/-! Check a completed entry point's call trace after each selected reply.
The verifier follows the reply out of a fold iteration and into the next
iteration or the continuation that runs after the fold. -/
namespace Buttermilk.Verification.ReplyHandoffs

open IR ReplyFlow

structure Operation where
  platform : String
  name : String
  deriving DecidableEq

def Operation.picks (op : Operation) (platform name : String) : Bool :=
  op.platform == platform && op.name == name

inductive Mode where
  | nextOrEnd
  | onlyRemaining
  deriving DecidableEq

inductive Requirement where
  | call (mode : Mode) (expected : Operation) (args : List Path)
  | returns (tag : String)

structure Rule where
  trigger : Operation
  tags : Tags
  requirement : Requirement

private def Rule.allowsMore (rule : Rule) : Bool :=
  match rule.requirement with
  | .call .nextOrEnd .. => true
  | _ => false

private def Rule.acceptsResult (rule : Rule) (result : Result) : Prop :=
  match rule.requirement with
  | .call mode _ _ => mode = .nextOrEnd
  | .returns tag => result = .tag tag []

def Selected (rule : Rule) (answers : List Answer) (call : Call) (reply : Result) : Prop :=
  rule.trigger.picks call.contract call.operation = true ∧
    ((answers.find? (·.call == call)).map (·.result)) = some reply ∧ ReplyFlow.Fits rule.tags reply

def Follows (rule : Rule) (reply : Result) : List Call → Prop
  | [] => False
  | call :: rest =>
    ∃ mode expected args, rule.requirement = .call mode expected args ∧
      expected.picks call.contract call.operation = true ∧
      ArgsModel reply (args.map ReplyFlow.Value.origin) call.arguments ∧
      (mode = .onlyRemaining → rest = [])

def Accepted (rule : Rule) (reply : Result) (calls : List Call) (result : Result) : Prop :=
  (calls = [] ∧ rule.acceptsResult result) ∨ Follows rule reply calls

/-- Each selected reply imposes its own obligation on the rest of the execution. -/
def Holds (rule : Rule) (answers : List Answer) (calls : List Call) (result : Result) : Prop :=
  ∀ before call after reply, calls = before ++ call :: after →
    Selected rule answers call reply → Accepted rule reply after result

private theorem Follows.append {rule reply first rest} (ok : Follows rule reply first)
    (quiet : rule.allowsMore = false → rest = []) : Follows rule reply (first ++ rest) := by
  cases first with
  | nil => contradiction
  | cons call tail =>
    obtain ⟨mode, expected, args, found, matchesOp, supplied, one⟩ := ok
    refine ⟨mode, expected, args, found, matchesOp, supplied, ?_⟩
    intro only
    have noMore : rule.allowsMore = false := by simp [Rule.allowsMore, found, only]
    simp [one only, quiet noMore]

private def Silent (steps : List IR.Step) : Prop :=
  ∀ {p answers ret env calls result}, RunsBodyIR p answers ret env steps calls result → calls = []

private def acceptsNoCalls (steps : List IR.Step) : Option { _u : Unit // Silent steps } :=
  match CallBound.certify (fun _ _ => true) 256 steps with
  | .error _ => none
  | .ok bound =>
    if zero : bound.val = 0 then some ⟨(), by
      intro p answers ret env calls result run
      have count := bound.property run
      simp [CallBound.count, zero] at count
      cases calls with
      | nil => rfl
      | cons first rest => exact False.elim (count first (by simp))⟩
    else none

private def silentUnlessAllowed (rule : Rule) (steps : List IR.Step) :
    Option { _u : Unit // rule.allowsMore = false → Silent steps } :=
  if only : rule.allowsMore = false then do
    let safe ← acceptsNoCalls steps
    return ⟨(), fun _ => safe.property⟩
  else some ⟨(), fun h => False.elim (only h)⟩

private def CheckCall (p : Program) (rule : Rule) (scope : Scope) (platform op : String)
    (args : List Expr) (rest : List IR.Step) : Prop :=
  ∀ {reply env tailEnv values tail answers ret result}, ReplyFlow.Fits rule.tags reply → ScopeModels reply scope env →
    EvalAllIR p env args values → RunsBodyIR p answers ret tailEnv rest tail result →
    Follows rule reply (⟨platform, op, values⟩ :: tail)

private def checkCall (p : Program) (rule : Rule) (scope : Scope) (fuel : Nat)
    (platform op : String) (args : List Expr) (rest : List IR.Step) :
    Option { _u : Unit // CheckCall p rule scope platform op args rest } := do
  match written : rule.requirement with
  | .returns _ => none
  | .call mode expected paths =>
    if picked : expected.picks platform op = true then
      if actual : args.map (expr p rule.tags scope fuel) = paths.map ReplyFlow.Value.origin then do
        let quiet ← silentUnlessAllowed rule rest
        return ⟨(), by
          intro reply env tailEnv values tail answers ret result fits model evaluated continues
          have supplied := allArgs_sound fuel fits model evaluated
          rw [actual] at supplied
          refine ⟨mode, expected, paths, written, picked, supplied, ?_⟩
          intro only
          exact quiet.property (by simp [Rule.allowsMore, written, only]) continues⟩
      else none
    else none

private inductive First where
  | empty (value : ReplyFlow.Value)
  | called
  deriving DecidableEq

private def First.sound (rule : Rule) (reply : Result) (calls : List Call) (result : Result) : First → Prop
  | .empty value => calls = [] ∧ Models reply value result
  | .called => Follows rule reply calls

private abbrev Inspection (p : Program) (rule : Rule) (scope : Scope) (steps : List IR.Step) (ret : Expr) :=
  Option { first : First // ∀ {reply env answers calls result}, ReplyFlow.Fits rule.tags reply →
    ScopeModels reply scope env → RunsBodyIR p answers ret env steps calls result →
    first.sound rule reply calls result }

private theorem selectRun {p answers ret env name type location subject arms rest calls result tag arm}
    (run : RunsBodyIR p answers ret env (.select name type location subject arms :: rest) calls result)
    (tagged : ∀ value, EvalIR p env subject value → ∃ fields, value = .tag tag fields)
    (chosen : arms.find? (·.1 == tag) = some arm) :
    ∃ armCalls tailCalls value, calls = armCalls ++ tailCalls ∧
      RunsBodyIR p answers arm.2.2 env arm.2.1 armCalls value ∧
      RunsBodyIR p answers ret ((name, value) :: env) rest tailCalls result := by
  cases run with
  | select eval found branch tail =>
    obtain ⟨_, same⟩ := tagged _ eval
    cases same
    rw [chosen] at found
    cases found
    exact ⟨_, _, _, rfl, branch, tail⟩

private def iterationScope (scope : Scope) (item acc : String) (template : ReplyFlow.Value) : Scope :=
  (acc, template) :: (item, .unknown) :: scope

private theorem iterationModel {reply scope env template state item acc value}
    (context : ScopeModels reply scope env) (model : Models reply template state) :
    ScopeModels reply (iterationScope scope item acc template) ((acc, state) :: (item, value) :: env) :=
  (context.bind item .unknown).bind acc model

private theorem repeatQuiet {p answers env item acc steps ret cursor state calls result template reply scope}
    (run : RunsFoldIR p answers env item acc steps ret cursor state calls result)
    (context : ScopeModels reply scope env) (model : Models reply template state)
    (quiet : ∀ {current value calls result},
      ScopeModels reply (iterationScope scope item acc template) ((acc, current) :: (item, value) :: env) →
      RunsBodyIR p answers ret ((acc, current) :: (item, value) :: env) steps calls result →
      calls = [] ∧ Models reply template result) :
    calls = [] ∧ Models reply template result := by
  suffices ∀ limit, cursor.remaining ≤ limit → calls = [] ∧ Models reply template result from this _ (Nat.le_refl _)
  intro limit fitsLimit
  induction limit generalizing cursor state calls result with
  | zero =>
    cases run with
    | done _ => exact ⟨rfl, model⟩
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    cases run with
    | done _ => exact ⟨rfl, model⟩
    | next advanced step rest =>
      obtain ⟨rfl, nextModel⟩ := quiet (iterationModel context model) step
      have smaller := ForCursor.advance_decreases advanced
      exact ih rest nextModel (by omega)

private theorem singletonCursor {reply values cursor}
    (modeled : Models reply (.listSize 1) values)
    (valid : ForCursor.ofResult values = some cursor) :
    ∃ item, cursor = .items [item] := by
  cases modeled with
  | listSize length =>
    rename_i items
    cases items with
    | nil => contradiction
    | cons head tail =>
      cases tail with
      | nil =>
        simp [ForCursor.ofResult] at valid
        exact ⟨head, valid.symm⟩
      | cons _ _ => simp at length

private theorem oneIteration {p answers env item acc steps ret only state calls result}
    (run : RunsFoldIR p answers env item acc steps ret (.items [only]) state calls result) :
    RunsBodyIR p answers ret ((acc, state) :: (item, only) :: env) steps calls result := by
  cases run with
  | done h => contradiction
  | next advanced step rest =>
    simp [ForCursor.advance] at advanced
    obtain ⟨rfl, rfl⟩ := advanced
    cases rest with
    | done _ => simpa using step
    | next h _ _ => contradiction

private abbrev FoldInspection (p : Program) (rule : Rule) (scope : Scope)
    (collection initial : Expr) (item acc : String) (body : List IR.Step) (stepValue : Expr) :=
  Option { first : First // ∀ {reply env answers values cursor state calls result},
    ReplyFlow.Fits rule.tags reply → ScopeModels reply scope env →
    EvalIR p env collection values → ForCursor.ofResult values = some cursor →
    EvalIR p env initial state →
    RunsFoldIR p answers env item acc body stepValue cursor state calls result →
    first.sound rule reply calls result }

-- A quiet fold preserves the modeled accumulator. A consuming fold has
-- an unconditional first call only when it is known to run one iteration.
private def inspectFold (p : Program) (rule : Rule) (scope : Scope) (fuel : Nat)
    (collection initial : Expr) (item acc : String) (body : List IR.Step) (stepValue : Expr)
    (inspection : Inspection p rule
      (iterationScope scope item acc (expr p rule.tags scope fuel initial)) body stepValue) :
    FoldInspection p rule scope collection initial item acc body stepValue := do
  let initialValue := expr p rule.tags scope fuel initial
  let one ← inspection
  match found : one.val with
  | .empty next =>
    if same : next = initialValue then
      return ⟨.empty initialValue, by
        intro reply env answers values cursor state calls result fits context _ _ seed run
        exact repeatQuiet run context (expr_sound fuel fits context seed) (by
          intro current value calls result modeled step
          have checked := one.property fits modeled step
          rw [found, same] at checked
          exact checked)⟩
    else none
  | .called =>
    if same : exprWithListSize p rule.tags scope fuel collection = .listSize 1 then
      return ⟨.called, by
        intro reply env answers values cursor state calls result fits context valuesRun canIterate seed run
        have cardinality := exprWithListSize_sound fuel fits context valuesRun
        rw [same] at cardinality
        obtain ⟨only, rfl⟩ := singletonCursor cardinality canIterate
        have checked := one.property fits (iterationModel context (expr_sound fuel fits context seed))
          (oneIteration run)
        rwa [found] at checked⟩
    else none

private def inspect (p : Program) (rule : Rule) : (fuel : Nat) → (scope : Scope) →
    (steps : List IR.Step) → (ret : Expr) → Inspection p rule scope steps ret
  | 0, _, _, _ => none
  | fuel + 1, scope, [], ret =>
    some ⟨.empty (expr p rule.tags scope fuel ret), by
      intro reply env answers calls result fits model run
      cases run with
      | nil ev => exact ⟨rfl, expr_sound fuel fits model ev⟩⟩
  | fuel + 1, scope, .bind name _ _ e :: rest, ret => do
    let tail ← inspect p rule fuel ((name, expr p rule.tags scope fuel e) :: scope) rest ret
    return ⟨tail.val, by
      intro reply env answers calls result fits model run
      cases run with
      | bind value continues => exact tail.property fits (model.bind name (expr_sound fuel fits model value)) continues⟩
  | fuel + 1, scope, .call platform op _ args :: rest, _ => do
    let call ← checkCall p rule scope fuel platform op args rest
    return ⟨.called, by
      intro reply env answers calls result fits model run
      cases run with
      | call supplied tail => exact call.property fits model supplied tail⟩
  | fuel + 1, scope, .ask _ _ _ platform op args :: rest, _ => do
    let call ← checkCall p rule scope fuel platform op args rest
    return ⟨.called, by
      intro reply env answers calls result fits model run
      cases run with
      | ask supplied _ tail => exact call.property fits model supplied tail⟩
  | fuel + 1, scope, .select name _ _ subject arms :: rest, ret => do
    match tagged : knownTag rule.tags (expr p rule.tags scope fuel subject) with
    | none => none
    | some tag =>
      match picked : arms.find? (·.1 == tag) with
      | none => none
      | some arm =>
        let front ← inspect p rule fuel scope arm.2.1 arm.2.2
        match known : front.val with
        | .empty returned =>
          let endOfBlock ← inspect p rule fuel ((name, returned) :: scope) rest ret
          return ⟨endOfBlock.val, by
            intro reply env answers calls result fits model run
            obtain ⟨_, _, value, rfl, first, tail⟩ := selectRun run
              (fun _ ev => knownTag_sound fits (expr_sound fuel fits model ev) tagged) picked
            have modeled := front.property fits model first
            rw [known] at modeled
            obtain ⟨rfl, modeled⟩ := modeled
            exact endOfBlock.property fits (model.bind name modeled) tail⟩
        | .called =>
          let quiet ← silentUnlessAllowed rule rest
          return ⟨.called, by
            intro reply env answers calls result fits model run
            obtain ⟨_, _, value, rfl, first, tail⟩ := selectRun run
              (fun _ ev => knownTag_sound fits (expr_sound fuel fits model ev) tagged) picked
            have checked := front.property fits model first
            rw [known] at checked
            exact Follows.append checked (fun only => quiet.property only tail)⟩
  | fuel + 1, scope, .fold output _ _ collection item _ acc initial body stepValue :: rest, ret => do
    let loop ← inspectFold p rule scope fuel collection initial item acc body stepValue
      (inspect p rule fuel (iterationScope scope item acc (expr p rule.tags scope fuel initial)) body stepValue)
    match found : loop.val with
    | .empty template =>
      let tail ← inspect p rule fuel ((output, template) :: scope) rest ret
      return ⟨tail.val, by
        intro reply env answers calls result fits model run
        cases run with
        | fold values cursor initial iterations continues =>
          have checked := loop.property fits model values cursor initial iterations
          rw [found] at checked
          obtain ⟨rfl, nextModel⟩ := checked
          exact tail.property fits (model.bind output nextModel) continues⟩
    | .called =>
      let quiet ← silentUnlessAllowed rule rest
      return ⟨.called, by
        intro reply env answers calls result fits model run
        cases run with
        | fold values cursor initial iterations continues =>
          have checked := loop.property fits model values cursor initial iterations
          rw [found] at checked
          exact Follows.append checked (fun only => quiet.property only continues)⟩
termination_by fuel => fuel

private abbrev QuietResult (p : Program) (rule : Rule) (scope : Scope) (steps : List IR.Step) (ret : Expr) :=
  Option { v : ReplyFlow.Value // ∀ {reply env answers calls result}, ReplyFlow.Fits rule.tags reply →
    ScopeModels reply scope env → RunsBodyIR p answers ret env steps calls result →
    calls = [] ∧ Models reply v result }

private def quietResult (p : Program) (rule : Rule) (fuel : Nat) (scope : Scope)
    (steps : List IR.Step) (ret : Expr) : QuietResult p rule scope steps ret := do
  let first ← inspect p rule fuel scope steps ret
  match found : first.val with
  | .empty value => return ⟨value, by
      intro reply env answers calls result fits model run
      have checked := first.property fits model run
      rw [found] at checked
      exact checked⟩
  | .called => none

private theorem locate {call : Call} {before after first rest}
    (atCall : first ++ rest = before ++ call :: after) :
    (∃ prior later, first = prior ++ call :: later ∧ after = later ++ rest) ∨
      (∃ prior, rest = prior ++ call :: after) := by
  induction first generalizing before with
  | nil => exact Or.inr ⟨before, atCall⟩
  | cons current first ih =>
    cases before with
    | nil =>
      injection atCall with same eq
      subst_vars
      exact Or.inl ⟨[], first, rfl, rfl⟩
    | cons earlier before =>
      injection atCall with _ eq
      rcases ih eq with ⟨prior, later, here, following⟩ | inRest
      · exact Or.inl ⟨current :: prior, later, by simp [here], following⟩
      · exact Or.inr inRest

private theorem headOrTail {first call : Call} {tail before after : List Call}
    (atCall : first :: tail = before ++ call :: after) :
    (first = call ∧ tail = after) ∨ ∃ prior, tail = prior ++ call :: after := by
  cases before with
  | nil =>
    injection atCall with same eq
    exact Or.inl ⟨same, eq⟩
  | cons _ prior =>
    injection atCall with _ eq
    exact Or.inr ⟨prior, eq⟩

-- Find every selected occurrence in one iteration. Its answer becomes
-- the symbolic origin, and the rest of that iteration must be quiet.
private def Captures (p : Program) (rule : Rule) (steps : List IR.Step) (ret : Expr)
    (values : List ReplyFlow.Value) : Prop :=
  ∀ {env answers calls result before call after reply}, RunsBodyIR p answers ret env steps calls result →
    calls = before ++ call :: after → Selected rule answers call reply →
    after = [] ∧ ∃ template ∈ values, Models reply template result

private abbrev Capture (p : Program) (rule : Rule) (steps : List IR.Step) (ret : Expr) :=
  Option { values : List ReplyFlow.Value // Captures p rule steps ret values }

-- Collect possible outcomes and keep the certificate for each alternative.
private def gather {α β : Type} {Sound : α → List β → Prop}
    (visit : ∀ x, Option { ys : List β // Sound x ys }) :
    ∀ xs : List α, Option { out : List β //
      ∀ x ∈ xs, ∃ ys, Sound x ys ∧ ∀ y ∈ ys, y ∈ out }
  | [] => some ⟨[], by simp⟩
  | first :: rest => do
    let a ← visit first
    let b ← gather visit rest
    return ⟨a.val ++ b.val, by
      intro x member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨a.val, a.property, fun y hy => List.mem_append_left _ hy⟩
      · obtain ⟨ys, checked, subset⟩ := b.property x later
        exact ⟨ys, checked, fun y hy => List.mem_append_right _ (subset y hy)⟩⟩

private def Carries (p : Program) (rule : Rule) (name : String) (steps : List IR.Step) (ret : Expr)
    (value : ReplyFlow.Value) (outputs : List ReplyFlow.Value) : Prop :=
  ∀ {reply env input answers calls result}, ReplyFlow.Fits rule.tags reply → Models reply value input →
    RunsBodyIR p answers ret ((name, input) :: env) steps calls result →
    calls = [] ∧ ∃ output ∈ outputs, Models reply output result

private def carry (p : Program) (rule : Rule) (fuel : Nat) (name : String) (steps : List IR.Step) (ret : Expr)
    (value : ReplyFlow.Value) : Option { outputs : List ReplyFlow.Value // Carries p rule name steps ret value outputs } := do
  let continuation ← quietResult p rule fuel [(name, value)] steps ret
  return ⟨[continuation.val], by
    intro reply env input answers calls result fits model run
    obtain ⟨quiet, result⟩ := continuation.property fits (ScopeModels.empty.bind name model) run
    exact ⟨quiet, _, by simp, result⟩⟩

private abbrev Arm := String × (List IR.Step × Expr)

private def ArmCarries (p : Program) (rule : Rule) (name : String) (steps : List IR.Step) (ret : Expr)
    (arm : Arm) (outputs : List ReplyFlow.Value) : Prop :=
  ∀ {env answers calls value before call after reply},
    RunsBodyIR p answers arm.2.2 env arm.2.1 calls value →
      calls = before ++ call :: after → Selected rule answers call reply →
    after = [] ∧ ∀ {nextCalls result},
      RunsBodyIR p answers ret ((name, value) :: env) steps nextCalls result →
      nextCalls = [] ∧ ∃ output ∈ outputs, Models reply output result

private def carryArm (p : Program) (rule : Rule) (fuel : Nat) (name : String) (steps : List IR.Step) (ret : Expr)
    (arm : Arm) (captured : Capture p rule arm.2.1 arm.2.2) :
    Option { outputs : List ReplyFlow.Value // ArmCarries p rule name steps ret arm outputs } := do
  let first ← captured
  let next ← gather (carry p rule fuel name steps ret) first.val
  return ⟨next.val, by
    intro env answers calls value before call after reply run atCall selected
    obtain ⟨quiet, template, member, modeled⟩ := first.property run atCall selected
    obtain ⟨out, follows, included⟩ := next.property template member
    refine ⟨quiet, ?_⟩
    intro nextCalls result tail
    obtain ⟨quiet, output, found, h⟩ := follows selected.2.2 modeled tail
    exact ⟨quiet, output, included output found, h⟩⟩

-- Split at the end of the iteration containing this selected call.
-- The remaining iterations start with the accumulator modeled by capture.
private theorem capturedSuffix {p rule item acc body stepValue outputs}
    (captured : Captures p rule body stepValue outputs)
    {answers env cursor state calls final}
    (run : RunsFoldIR p answers env item acc body stepValue cursor state calls final) :
    ∀ {before call after reply}, calls = before ++ call :: after → Selected rule answers call reply →
      ∃ template ∈ outputs, ∃ remaining seed,
        Models reply template seed ∧
        RunsFoldIR p answers env item acc body stepValue remaining seed after final := by
  suffices ∀ limit, cursor.remaining ≤ limit →
      ∀ {before call after reply}, calls = before ++ call :: after → Selected rule answers call reply →
        ∃ template ∈ outputs, ∃ remaining seed,
          Models reply template seed ∧
          RunsFoldIR p answers env item acc body stepValue remaining seed after final from by
    intro before call after reply atCall chosen
    exact this _ (Nat.le_refl _) atCall chosen
  intro limit fits
  induction limit generalizing cursor state calls with
  | zero =>
    intro before call after reply split selected
    cases run with
    | done _ => cases before <;> contradiction
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    intro before call after reply split selected
    cases run with
    | done _ => cases before <;> contradiction
    | next advanced first later =>
      rcases locate split with ⟨prior, leftover, atCall, following⟩ | ⟨prior, atCall⟩
      · obtain ⟨rfl, template, found, model⟩ := captured first atCall selected
        exact ⟨template, found, _, _, model, by simpa [following] using later⟩
      · have smaller := ForCursor.advance_decreases advanced
        exact ih later (by omega) atCall selected

private def CarriesThroughFold (p : Program) (rule : Rule) (output item acc : String)
    (body : List IR.Step) (stepValue : Expr) (rest : List IR.Step) (ret : Expr)
    (template : ReplyFlow.Value) (outputs : List ReplyFlow.Value) : Prop :=
  ∀ {reply env answers cursor state calls final tailCalls result},
    ReplyFlow.Fits rule.tags reply → Models reply template state →
    RunsFoldIR p answers env item acc body stepValue cursor state calls final →
    RunsBodyIR p answers ret ((output, final) :: env) rest tailCalls result →
    calls = [] ∧ tailCalls = [] ∧ ∃ output ∈ outputs, Models reply output result

private def carryThroughFold (p : Program) (rule : Rule) (fuel : Nat) (output item acc : String)
    (body : List IR.Step) (stepValue : Expr) (rest : List IR.Step) (ret : Expr) (template : ReplyFlow.Value) :
    Option { outputs : List ReplyFlow.Value // CarriesThroughFold p rule output item acc body stepValue rest ret template outputs } := do
  let one ← quietResult p rule fuel (iterationScope [] item acc template) body stepValue
  if preserved : one.val = template then
    let tail ← carry p rule fuel output rest ret template
    return ⟨tail.val, by
      intro reply env answers cursor state calls final tailCalls result fits model loop continues
      obtain ⟨quiet, finalModel⟩ := repeatQuiet loop ScopeModels.empty model (by
        intro current value calls result context step
        have checked := one.property fits context step
        rwa [preserved] at checked)
      exact ⟨quiet, tail.property fits finalModel continues⟩⟩
  else none

private def capture (p : Program) (rule : Rule) : (fuel : Nat) → (steps : List IR.Step) →
    (ret : Expr) → Capture p rule steps ret
  | 0, _, _ => none
  | _ + 1, [], _ => some ⟨[], by
      intro env answers calls result before call after reply run atCall selected
      cases run
      cases before <;> contradiction⟩
  | fuel + 1, .bind _ _ _ _ :: rest, ret => do
    let tail ← capture p rule fuel rest ret
    return ⟨tail.val, by
      intro env answers calls result before call after reply run atCall selected
      cases run with
      | bind _ next => exact tail.property next atCall selected⟩
  | fuel + 1, .call platform op _ _ :: rest, ret => do
    if other : rule.trigger.picks platform op = false then
      let tail ← capture p rule fuel rest ret
      return ⟨tail.val, by
        intro env answers calls result before call after reply run atCall selected
        cases run with
        | call _ next =>
          rcases headOrTail atCall with ⟨rfl, _⟩ | ⟨earlier, split⟩
          · simp [Selected, other] at selected
          · exact tail.property next split selected⟩
    else none
  | fuel + 1, .ask name _ _ platform op _ :: rest, ret => do
    let tail ← capture p rule fuel rest ret
    if picked : rule.trigger.picks platform op = true then
      let found ← quietResult p rule fuel [(name, .origin [])] rest ret
      return ⟨found.val :: tail.val, by
        intro env answers calls result before call after reply run atCall selected
        cases run with
        | ask _ returned next =>
          rcases headOrTail atCall with ⟨rfl, eq⟩ | ⟨earlier, split⟩
          · have answer := selected.2.1
            rw [returned] at answer
            cases answer
            obtain ⟨quiet, model⟩ := found.property selected.2.2
              (ScopeModels.empty.bind name (.origin (path := []) rfl)) next
            exact ⟨eq ▸ quiet, _, by simp, model⟩
          · obtain ⟨quiet, shape, member, model⟩ := tail.property next split selected
            exact ⟨quiet, shape, by simp [member], model⟩⟩
    else
      return ⟨tail.val, by
        intro env answers calls result before call after reply run atCall selected
        cases run with
        | ask _ _ next =>
          rcases headOrTail atCall with ⟨rfl, _⟩ | ⟨earlier, split⟩
          · exact False.elim (picked selected.1)
          · exact tail.property next split selected⟩
  | fuel + 1, .select name _ _ _ arms :: rest, ret => do
    let front ← gather (fun arm => carryArm p rule fuel name rest ret arm
      (capture p rule fuel arm.2.1 arm.2.2)) arms
    let tail ← capture p rule fuel rest ret
    return ⟨front.val ++ tail.val, by
      intro env answers calls result before call after reply run atCall selected
      cases run with
      | select _ picked branch continues =>
        rcases locate atCall with ⟨earlier, later, split, following⟩ | ⟨earlier, split⟩
        · obtain ⟨outputs, checked, included⟩ := front.property _ (List.mem_of_find?_eq_some picked)
          obtain ⟨rfl, continuesHere⟩ := checked branch split selected
          obtain ⟨rfl, value, member, model⟩ := continuesHere continues
          exact ⟨following, value, List.mem_append_left _ (included value member), model⟩
        · obtain ⟨quiet, value, member, model⟩ := tail.property continues split selected
          exact ⟨quiet, value, List.mem_append_right _ member, model⟩⟩
  | fuel + 1, .fold output _ _ _ item _ acc _ body stepValue :: rest, ret => do
    let inner ← capture p rule fuel body stepValue
    let continuations ← gather (carryThroughFold p rule fuel output item acc body stepValue rest ret) inner.val
    let tail ← capture p rule fuel rest ret
    return ⟨continuations.val ++ tail.val, by
      intro env answers calls result before call after reply run atCall selected
      cases run with
      | fold _ _ _ loop continues =>
        rcases locate atCall with ⟨prior, later, split, following⟩ | ⟨prior, split⟩
        · obtain ⟨template, member, _, _, modeled, iterations⟩ := capturedSuffix inner.property loop split selected
          obtain ⟨outputs, checked, included⟩ := continuations.property template member
          obtain ⟨rfl, rfl, value, found, model⟩ := checked selected.2.2 modeled iterations continues
          exact ⟨following, value, List.mem_append_left _ (included value found), model⟩
        · obtain ⟨quiet, value, member, model⟩ := tail.property continues split selected
          exact ⟨quiet, value, List.mem_append_right _ member, model⟩⟩
termination_by fuel => fuel

private abbrev CheckedFinish (p : Program) (rule : Rule) (scope : Scope) (steps : List IR.Step) (ret : Expr) :=
  Option { _u : Unit // ∀ {reply env answers calls result}, ReplyFlow.Fits rule.tags reply →
    ScopeModels reply scope env → RunsBodyIR p answers ret env steps calls result → Accepted rule reply calls result }

private def checkReturn (rule : Rule) (value : ReplyFlow.Value) :
    Option { _u : Unit // ∀ {reply result}, Models reply value result → rule.acceptsResult result } :=
  match goal : rule.requirement with
  | .call .nextOrEnd .. => some ⟨(), by intros; simp [Rule.acceptsResult, goal]⟩
  | .call .onlyRemaining .. => none
  | .returns tag =>
    if expected : value = .choice tag [] then some ⟨(), by
      intro reply result modeled
      rw [expected] at modeled
      cases modeled with
      | choice fields =>
        cases fields
        simp [Rule.acceptsResult, goal]⟩
    else none

private def finishInspection {p rule scope steps ret}
    (inspection : Inspection p rule scope steps ret) : CheckedFinish p rule scope steps ret := do
  let inspected ← inspection
  match found : inspected.val with
  | .called => return ⟨(), by
      intro reply env answers calls result fits model run
      have checked := inspected.property fits model run
      rw [found] at checked
      exact Or.inr checked⟩
  | .empty value =>
    let checkedReturn ← checkReturn rule value
    return ⟨(), by
      intro reply env answers calls result fits model run
      have checked := inspected.property fits model run
      rw [found] at checked
      exact Or.inl ⟨checked.1, checkedReturn.property checked.2⟩⟩

-- Follow a pending obligation through the rest of the entry point, including
-- folds that may either make the first call or have no items to visit.
private def checkFinish (p : Program) (rule : Rule) : (fuel : Nat) → (scope : Scope) →
    (steps : List IR.Step) → (ret : Expr) → CheckedFinish p rule scope steps ret
  | 0, _, _, _ => none
  | fuel + 1, scope, .bind name _ _ bound :: rest, ret => do
    let tail ← checkFinish p rule fuel ((name, exprWithListSize p rule.tags scope fuel bound) :: scope) rest ret
    return ⟨(), by
      intro reply env answers calls result fits model run
      cases run with
      | bind value continues => exact tail.property fits (model.bind name (exprWithListSize_sound fuel fits model value)) continues⟩
  | fuel + 1, scope, .select name _ _ subject arms :: rest, ret => do
    match tagged : knownTag rule.tags (expr p rule.tags scope fuel subject) with
    | none => none
    | some tag =>
      match picked : arms.find? (·.1 == tag) with
      | none => none
      | some arm =>
        let front ← inspect p rule fuel scope arm.2.1 arm.2.2
        match known : front.val with
        | .empty returned =>
          let endOfBlock ← checkFinish p rule fuel ((name, returned) :: scope) rest ret
          return ⟨(), by
            intro reply env answers calls result fits model run
            obtain ⟨_, _, _, rfl, first, tail⟩ := selectRun run
              (fun _ ev => knownTag_sound fits (expr_sound fuel fits model ev) tagged) picked
            have modeled := front.property fits model first
            rw [known] at modeled
            obtain ⟨rfl, modeled⟩ := modeled
            exact endOfBlock.property fits (model.bind name modeled) tail⟩
        | .called =>
          let quiet ← silentUnlessAllowed rule rest
          return ⟨(), by
            intro reply env answers calls result fits model run
            obtain ⟨_, _, _, rfl, first, tail⟩ := selectRun run
              (fun _ ev => knownTag_sound fits (expr_sound fuel fits model ev) tagged) picked
            have checked := front.property fits model first
            rw [known] at checked
            exact Or.inr (Follows.append checked (fun only => quiet.property only tail))⟩
  | fuel + 1, scope, .fold output _ _ collection item _ acc initial body stepValue :: rest, ret => do
    let seed := expr p rule.tags scope fuel initial
    let one ← inspect p rule fuel (iterationScope scope item acc seed) body stepValue
    match inspectFold p rule scope fuel collection initial item acc body stepValue (some one) with
    | some loop =>
      match found : loop.val with
      | .empty template =>
        let tail ← checkFinish p rule fuel ((output, template) :: scope) rest ret
        return ⟨(), by
          intro reply env answers calls result fits model run
          cases run with
          | fold values cursor initial iterations continues =>
            have checked := loop.property fits model values cursor initial iterations
            rw [found] at checked
            obtain ⟨rfl, nextModel⟩ := checked
            exact tail.property fits (model.bind output nextModel) continues⟩
      | .called =>
        let quiet ← silentUnlessAllowed rule rest
        return ⟨(), by
          intro reply env answers calls result fits model run
          cases run with
          | fold values cursor initial iterations continues =>
            have checked := loop.property fits model values cursor initial iterations
            rw [found] at checked
            exact Or.inr (Follows.append checked (fun only => quiet.property only continues))⟩
    | none =>
      if optional : rule.allowsMore = true then
        if called : one.val = .called then
          let empty ← checkFinish p rule fuel ((output, seed) :: scope) rest ret
          return ⟨(), by
            intro reply env answers calls result fits model run
            cases run with
            | fold _ _ initialRun iterations continues =>
              have initialModel := expr_sound fuel fits model initialRun
              cases iterations with
              | done _ => exact empty.property fits (model.bind output initialModel) continues
              | next _ first _ =>
                have checked := one.property fits (iterationModel model initialModel) first
                rw [called] at checked
                apply Or.inr
                rw [List.append_assoc]
                exact Follows.append checked (fun only => by simp [optional] at only)⟩
        else none
      else none
  | fuel + 1, scope, steps, ret => finishInspection (inspect p rule fuel scope steps ret)
termination_by fuel => fuel

private def Continuation (p : Program) (rule : Rule) (output item acc : String)
    (body : List IR.Step) (stepValue : Expr) (rest : List IR.Step) (ret : Expr)
    (template : ReplyFlow.Value) : Prop :=
  ∀ {reply env answers cursor state calls final tailCalls result},
    ReplyFlow.Fits rule.tags reply → Models reply template state →
    RunsFoldIR p answers env item acc body stepValue cursor state calls final →
    RunsBodyIR p answers ret ((output, final) :: env) rest tailCalls result →
    Accepted rule reply (calls ++ tailCalls) result

-- The fold may finish immediately. Otherwise a following iteration must
-- make the expected call or preserve the symbolic accumulator without calls.
private def checkContinuation (p : Program) (rule : Rule) (fuel : Nat) (output item acc : String)
    (body : List IR.Step) (stepValue : Expr) (rest : List IR.Step) (ret : Expr) (template : ReplyFlow.Value) :
    Option { _u : Unit // Continuation p rule output item acc body stepValue rest ret template } := do
  let finish ← checkFinish p rule fuel [(output, template)] rest ret
  let one ← inspect p rule fuel (iterationScope [] item acc template) body stepValue
  match found : one.val with
  | .called =>
    if optional : rule.allowsMore = true then
      return ⟨(), by
        intro reply env answers cursor state calls final tailCalls result fits model run tail
        cases run with
        | done _ => exact finish.property fits (ScopeModels.empty.bind output model) tail
        | next _ step _ =>
          have checked := one.property fits (iterationModel ScopeModels.empty model) step
          rw [found] at checked
          apply Or.inr
          rw [List.append_assoc]
          exact Follows.append checked (fun only => by simp [optional] at only)⟩
    else none
  | .empty next =>
    if same : next = template then
      return ⟨(), by
        intro reply env answers cursor state calls final tailCalls result fits model run tail
        obtain ⟨rfl, preserved⟩ := repeatQuiet run ScopeModels.empty model (by
          intro current value calls result modeled step
          have checked := one.property fits modeled step
          rw [found, same] at checked
          exact checked)
        exact finish.property fits (ScopeModels.empty.bind output preserved) tail⟩
    else none

private def NoTrigger (rule : Rule) (steps : List IR.Step) : Prop :=
  ∀ {p answers ret env calls result call reply}, RunsBodyIR p answers ret env steps calls result →
    call ∈ calls → Selected rule answers call reply → False

private def excludeTrigger (rule : Rule) (steps : List IR.Step) : Option { _u : Unit // NoTrigger rule steps } :=
  match CallBound.certify rule.trigger.picks 256 steps with
  | .error _ => none
  | .ok bound =>
    if zero : bound.val = 0 then some ⟨(), by
      intro p answers ret env calls result call reply run present selected
      have count := bound.property run
      rw [zero] at count
      have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)
      have member : call ∈ calls.filter (fun c => rule.trigger.picks c.contract c.operation) :=
        List.mem_filter.mpr ⟨present, selected.1⟩
      rw [nil] at member
      contradiction⟩
    else none

private abbrev CheckedBody (p : Program) (rule : Rule) (steps : List IR.Step) (ret : Expr) :=
  Option { _u : Unit // ∀ {answers env calls result}, RunsBodyIR p answers ret env steps calls result →
    Holds rule answers calls result }

private def checkBody (p : Program) (rule : Rule) : (fuel : Nat) → (steps : List IR.Step) →
    (ret : Expr) → CheckedBody p rule steps ret
  | 0, _, _ => none
  | fuel + 1, .bind _ _ _ _ :: rest, ret => do
    let checked ← checkBody p rule fuel rest ret
    return ⟨(), by
      intro answers env calls result run
      cases run with
      | bind _ continues => exact checked.property continues⟩
  | fuel + 1, .fold output _ _ _ item _ acc _ body stepValue :: rest, ret => do
    let captured ← capture p rule fuel body stepValue
    let continuations ← gather
      (Sound := fun value (_ : List Unit) => Continuation p rule output item acc body stepValue rest ret value)
      (fun value => do
        let checked ← checkContinuation p rule fuel output item acc body stepValue rest ret value
        return ⟨[], checked.property⟩) captured.val
    let tail ← checkBody p rule fuel rest ret
    return ⟨(), by
      intro answers env calls result run before call after reply atCall selected
      cases run with
      | fold _ _ _ iterations finish =>
        rcases locate atCall with ⟨prior, later, split, following⟩ | ⟨prior, split⟩
        · obtain ⟨template, member, _, _, modeled, suffix⟩ :=
            capturedSuffix captured.property iterations split selected
          rw [following]
          exact (continuations.property template member).choose_spec.1 selected.2.2 modeled suffix finish
        · exact tail.property finish prior call after reply split selected⟩
  | fuel + 1, steps, ret => do
    match excludeTrigger rule steps with
    | some quiet =>
      return ⟨(), by
        intro answers env calls result run before call after reply split selected
        exact False.elim (quiet.property run (by rw [split]; simp) selected)⟩
    | none =>
      let captured ← capture p rule fuel steps ret
      let returns ← gather
        (Sound := fun value (_ : List Unit) =>
          ∀ {reply result}, Models reply value result → rule.acceptsResult result)
        (fun value => do
          let checked ← checkReturn rule value
          return ⟨[], checked.property⟩) captured.val
      return ⟨(), by
        intro answers env calls result run before call after reply split selected
        obtain ⟨quiet, template, member, model⟩ := captured.property run split selected
        exact Or.inl ⟨quiet, (returns.property template member).choose_spec.1 model⟩⟩
termination_by fuel => fuel

private def operation (file : File) (f : FnDecl) (platform name : Name) : Option ContractOpDecl := do
  guard (f.needs.any (·.text == platform.text))
  let declared ← file.contractNamed? platform.text
  declared.opNamed? name.text

-- A selected tag supplies the field names available on a choice. Record
-- fields are available without any refinement.
private def replyType (file : File) (tags : Tags) : String → Path → Path → Option String
  | type, _, [] => some type
  | type, earlier, key :: rest => do
    let t ← file.typeNamed? type
    let parts ← match t.body with
      | .parts parts => some parts
      | .choices _ => (tags.lookup earlier).bind fun tag => (choiceOf? file type tag).map (·.parts)
      | _ => none
    let field ← parts.find? (·.name.text == key)
    replyType file tags field.type.text (earlier ++ [key]) rest

private def replyTags : Condition → Option Tags
  | .compare (.path reply parts) .eq (.path tag []) => do
    guard (reply.text == "reply")
    return [(parts.map (·.text), tag.text)]
  | .both left right => do return (← replyTags left) ++ (← replyTags right)
  | _ => none

private def checkedTags (file : File) (type : String) (guardWritten : Option Condition) : Option Tags := do
  let tags ← match guardWritten with
    | some condition => replyTags condition
    | none => some []
  let paths := tags.map Prod.fst
  guard (paths.eraseDups.length == paths.length)
  for (path, tag) in tags do
    let selected ← replyType file tags type [] path
    let _ ← choiceOf? file selected tag
    pure ()
  return tags

private def replyArgs (file : File) (type : String) (tags : Tags) :
    List ParamDecl → List Buttermilk.Value → Option (List Path)
  | [], [] => some []
  | p :: ps, .path head parts :: more => do
    guard (head.text == "reply")
    let path := parts.map (·.text)
    let actual ← replyType file tags type [] path
    guard (p.type.text == "any" || p.type.text == actual)
    return path :: (← replyArgs file type tags ps more)
  | _, _ => none

private def returnRule (file : File) (f : FnDecl) (whenWritten : Option Condition)
    (name platform op : Name) (count : String) (result tag : Name) : Option Rule := do
  guard (name.text == "remainingCalls" && count.toNat? == some 0 && result.text == "result")
  guard (!f.params.any (·.name.text == tag.text))
  let trigger ← operation file f platform op
  guard (trigger.result.text != "unit")
  let choice ← choiceOf? file f.result.text tag.text
  guard choice.parts.isEmpty
  let tags ← checkedTags file trigger.result.text whenWritten
  return ⟨⟨platform.text, op.text⟩, tags, .returns tag.text⟩

def fromClaim (file : File) (f : FnDecl) (claim : Claim) : Option Rule := do
  match claim.holds with
  | .compare (.call name [.path platform [op]]) .eq (.method (.path nextPlatform []) nextOp args _) =>
    let mode ← match name.text with
      | "nextCallOrEnd" => some Mode.nextOrEnd
      | "onlyRemainingCall" => some Mode.onlyRemaining
      | _ => none
    let trigger ← operation file f platform op
    guard (trigger.result.text != "unit")
    let expected ← operation file f nextPlatform nextOp
    let tags ← checkedTags file trigger.result.text claim.given
    let declared ← replyArgs file trigger.result.text tags expected.params args
    return ⟨⟨platform.text, op.text⟩, tags, .call mode ⟨nextPlatform.text, nextOp.text⟩ declared⟩
  | .both (.compare (.call name [.path platform [op]]) .eq (.number count _))
          (.compare (.path result []) .eq (.path tag []))
  | .both (.compare (.path result []) .eq (.path tag []))
          (.compare (.call name [.path platform [op]]) .eq (.number count _)) =>
    returnRule file f claim.given name platform op count result tag
  | _ => none

def passes (file : File) (f : FnDecl) (rule : Rule) : Bool :=
  let p := IR.lowerSource "verification.bm" file
  match p.functions.find? (·.name == f.name.text) with
  | none => false
  | some fn => (checkBody p rule 256 fn.steps fn.returnValue).isSome

/-- A checked reply rule holds on every completed source execution. -/
theorem passes_sound {file : File} {f : FnDecl} {rule : Rule}
    (ok : passes file f rule = true) (valid : check file = [])
    (selected : file.fnNamed? f.name.text = some f) {answers depth args calls result}
    (arity : f.params.length = args.length)
    (run : Source.RunBody file answers depth (bindParams f.params args)
      f.steps f.returnValue f.result.text calls result) : Holds rule answers calls result := by
  obtain ⟨fn, found, actual⟩ :=
    IR.checked_lowerSource_function_preserves (source := "verification.bm") valid selected arity run
  simp only [passes, found] at ok
  cases h : checkBody (IR.lowerSource "verification.bm" file) rule 256 fn.steps fn.returnValue with
  | none => simp [h] at ok
  | some verified => exact verified.property actual

end Buttermilk.Verification.ReplyHandoffs
