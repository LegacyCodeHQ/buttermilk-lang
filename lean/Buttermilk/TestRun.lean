import Buttermilk.IR
import Buttermilk.MatchLower
import Buttermilk.Verification

/-!
# Running tests in the checker

Every value in a test is known before it runs: its values and answers are written
in it, and Buttermilk code has no other source of values. So the checker runs each
test of a valid file, as the reference does, and reports what only a run finds
(notebook: reference/contracts): a call no answer is given for (X4), a second
answer to one call (X6), and an answer no call uses (U12). When Buttermilk has
values not known in advance, these become errors of the run.
-/

namespace Buttermilk.IR

/-- Why a run stopped: a call with no answer, or anything else. -/
inductive Stop where
  | noAnswer (call : Call)
  | other

mutual
/-- What running an entry point's IR steps does, as `runBodyIR`, telling why it
stops. -/
def runBodyDiag (p : Program) (answers : List Answer) :
    Expr → List (String × Result) → List Step → Except Stop (List Call × Result)
  | ret, env, [] =>
    match evalExpr p evalFuel env ret with
    | some r => .ok ([], r)
    | none => .error .other
  | ret, env, .bind name _ _ value :: steps =>
    match evalExpr p evalFuel env value with
    | some a => runBodyDiag p answers ret ((name, a) :: env) steps
    | none => .error .other
  | ret, env, .call contract operation _ arguments :: steps =>
    match evalAllIR p env arguments with
    | some rs => (runBodyDiag p answers ret env steps).map fun (lines, r) => (⟨contract, operation, rs⟩ :: lines, r)
    | none => .error .other
  | ret, env, .ask name _ _ contract operation arguments :: steps =>
    match evalAllIR p env arguments with
    | some rs =>
      let call : Call := ⟨contract, operation, rs⟩
      match answers.find? (·.call == call.answerKey) with
      | some ans => (runBodyDiag p answers ret ((name, ans.result) :: env) steps).map
          fun (lines, r) => (call :: lines, r)
      | none => .error (.noAnswer call)
    | none => .error .other
  | ret, env, .select name _ _ subject arms :: steps =>
    match evalExpr p evalFuel env subject with
    | some (.tag tag _) =>
      match selected : arms.find? (·.1 == tag) with
      | some arm => do
        have smaller := selectedSteps_smaller selected
        let (armCalls, a) ← runBodyDiag p answers arm.2.2 env arm.2.1
        let (restCalls, r) ← runBodyDiag p answers ret ((name, a) :: env) steps
        .ok (armCalls ++ restCalls, r)
      | none => .error .other
    | _ => .error .other
  | ret, env, .fold name _ _ collection item _ accumulator initial body stepValue :: steps => do
    let some values := evalExpr p evalFuel env collection | .error .other
    let some cursor := ForCursor.ofResult values | .error .other
    let some seed := evalExpr p evalFuel env initial | .error .other
    let (foldCalls, final) ← runFoldDiag p answers env item accumulator body stepValue cursor seed
    let (restCalls, result) ← runBodyDiag p answers ret ((name, final) :: env) steps
    .ok (foldCalls ++ restCalls, result)
termination_by _ _ steps => (sizeOf steps, 0)

def runFoldDiag (p : Program) (answers : List Answer) (env : List (String × Result))
    (item accumulator : String) (body : List Step) (stepValue : Expr) (cursor : ForCursor) (state : Result) :
    Except Stop (List Call × Result) :=
  match next : cursor.advance with
  | none => .ok ([], state)
  | some (value, rest) => do
    have smaller := ForCursor.advance_decreases next
    let (firstCalls, nextState) ← runBodyDiag p answers stepValue ((accumulator, state) :: (item, value) :: env) body
    let (moreCalls, final) ← runFoldDiag p answers env item accumulator body stepValue rest nextState
    .ok (firstCalls ++ moreCalls, final)
termination_by (sizeOf body + 1, cursor.remaining)
end

/-- An error at a place in the `.bm` file. -/
def errorAt (id : ErrorId) (message fix found : String) (at_ : At) : Error :=
  { id, message, position := ⟨at_.line, at_.column⟩, found := .text found, fix }

/-- The errors running one test finds, with its answers so far and where each was
written. -/
def runTestErrors (p : Program) (test : Test) :
    List (Answer × At) → List (String × Result) → List TestStep → Expr → List Error
  | answers, env, .bind name _ _ value :: steps, call =>
    match evalExpr p evalFuel env value with
    | some a => runTestErrors p test answers ((name, a) :: env) steps call
    | none => []
  | answers, env, .answer contract operation at_ arguments value :: steps, call =>
    match evalAllIR p env arguments, evalExpr p evalFuel env value with
    | some rs, some a =>
      let c : Call := ⟨contract, operation, rs.map Result.answerKey⟩
      match answers.find? (·.1.call == c) with
      | some (_, first) =>
        errorAt .X6 s!"`{c.show}` already has an answer in `{test.name}`, at {first.line}:{first.column}"
          "remove this answer" contract at_ :: runTestErrors p test answers env steps call
      | none => runTestErrors p test (answers ++ [(⟨c, a⟩, at_)]) env steps call
    | _, _ => []
  | answers, env, [], .apply fn arguments _ =>
    match p.functions.find? (·.name == fn), evalArgsIR p evalFuel env arguments with
    | some g, some rs =>
      match runBodyDiag p (answers.map (·.1)) g.returnValue (bindNames g.params rs) g.steps with
      | .ok (calls, _) =>
        (answers.filter fun (ans, _) => !calls.any fun c => c.answerKey == ans.call).map fun (ans, at_) =>
          errorAt .U12 s!"the answer to `{ans.call.show}` is never used in `{test.name}`"
            "remove it, or give the call it answers" ans.call.contract at_
      | .error (.noAnswer c) =>
        [errorAt .X4 s!"`{c.show}` has no answer in `{test.name}`"
          s!"add `{c.show} returns …` to the test" test.name test.at_]
      | .error .other => []
    | _, _ => []
  | _, _, _, _ => []

/-- The errors running a valid file's tests finds (X4, X6, U12). -/
def runErrors (file : File) : List Error :=
  let p := lowerSource "" file
  p.tests.flatMap fun t => runTestErrors p t [] [] t.steps t.call

end Buttermilk.IR

namespace Buttermilk

/-- Check types first, verify the contracts, then lower and run any tests. -/
def checkAll (file : File) (matchFunctions : Bool := true) : List Error :=
  match check file matchFunctions with
  | [] =>
    match verify file with
    | [] => IR.runErrors file
    | errors => errors
  | errors => errors

/-- A file accepted by the match-free check satisfies the original validity rules. -/
theorem valid_of_checkAll (file : File) (h : checkAll file false = []) : Valid file := by
  unfold checkAll at h
  cases hc : check file false with
  | nil => exact (check_eq_nil_iff file).mp hc
  | cons e es => rw [hc] at h; cases h

/-- Success at the public check gate implies successful contract verification. -/
theorem verified_of_checkAll (file : File) {matchFunctions : Bool} (h : checkAll file matchFunctions = []) : verify file = [] := by
  unfold checkAll at h
  split at h <;> try contradiction
  split at h <;> first | assumption | contradiction

end Buttermilk
