import ButtermilkText.Command
import Lean

/-!
# Reporter's pause gate

An installation waits until its deadline. A pending pause blocks a page
request even when its retry would otherwise be eligible.
-/

namespace ButtermilkTest.ReporterPauseGate

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/Reporter/recovery_policy.bm"

private def dependencies : List (String × String) :=
  [("page_retry", include_str "../../targets/conformance/Reporter/page_retry.bm")]

#guard (checkCommand "recovery_policy.bm" source dependencies).exit == 0

private def code : List IR.Function :=
  match readProgram source dependencies with
  | .ok file => (IR.lowerSource "recovery_policy.bm" file.forIR).functions.filter
      fun f => ["mayRequestPage", "mayAttempt", "mayUseInstallation", "pauseAccessAt"].contains f.name
  | .error _ => []

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for IR.At
deriving instance Lean.ToExpr for IR.RefKind
deriving instance Lean.ToExpr for IR.OpKind
deriving instance Lean.ToExpr for IR.Expr
deriving instance Lean.ToExpr for IR.Step
deriving instance Lean.ToExpr for IR.Function

open Lean in
local elab "pauseCodeIR" : term => do
  let functions ← unsafe Meta.evalExpr (List IR.Function) (mkApp (mkConst ``List [Level.zero])
    (mkConst ``Buttermilk.IR.Function)) (mkConst ``code)
  if functions.length != 4 then throwError "could not find all of Reporter's pause functions"
  return toExpr functions

private def functions : List IR.Function := pauseCodeIR

#guard Lean.toExpr functions == Lean.toExpr code

private def program : IR.Program :=
  { source := "recovery_policy.bm", types := [], operations := [], contracts := [], values := [], functions }

private def request := program.functions.find? (·.name == "mayRequestPage")
private def pauseGate := program.functions.find? (·.name == "mayUseInstallation")

private def knownPause (installation : String) (resume : Int) : Result :=
  .tag "paused" [("pause", .parts [("installationId", .text installation), ("resumeAt", .number resume)])]

private def retryState (slot : Int) (phase : String) (earliest : Int) : Result :=
  .parts [("slot", .number slot), ("phase", .tag phase []), ("earliestAttempt", .number earliest)]

private def eval (fn : Option IR.Function) (args : List Result) : Option Result :=
  fn.bind fun f => IR.evalBodyIR program 32 (IR.bindNames f.params args) f.steps f.returnValue

local macro "simp_pause_eval" : tactic =>
  `(tactic| simp [eval, request, pauseGate, program, functions, knownPause, retryState,
    IR.bindNames, IR.evalBodyIR, IR.evalExpr, IR.evalArgsIR, IR.evalFieldsIR,
    IR.conditionTag, Op.test, List.lookup, List.find?, *])

set_option maxRecDepth 4096 in
theorem same_installation_waits (installation : String) (deadline now : Int) (early : now < deadline) :
    eval pauseGate [knownPause installation deadline, .text installation, .number now] =
      some (.tag "blocked" []) := by
  simp_pause_eval

set_option maxRecDepth 4096 in
theorem resumes_at_deadline (installation : String) (deadline : Int) :
    eval pauseGate [knownPause installation deadline, .text installation, .number deadline] =
      some (.tag "allowed" []) := by
  simp_pause_eval

inductive Phase where
  | ready | waitingAfterFirstFailure | waitingAfterSecondFailure | deferred

def Phase.tag : Phase → String
  | .ready => "ready"
  | .waitingAfterFirstFailure => "waitingAfterFirstFailure"
  | .waitingAfterSecondFailure => "waitingAfterSecondFailure"
  | .deferred => "deferred"

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem installation_pause_still_blocks_retry (installation : String)
    (deadline now slot saved earliest : Int) (phase : Phase) (accessAllowed : Bool)
    (early : now < deadline) :
    eval request [retryState saved phase.tag earliest, knownPause installation deadline,
      .tag (if accessAllowed then "allowed" else "blocked") [], .text installation, .number slot, .number now] =
      some (.tag "blocked" []) := by
  cases accessAllowed
  · simp_pause_eval
  · by_cases older : slot < saved
    · simp_pause_eval
    · by_cases tooEarly : now < earliest
      · simp_pause_eval
      · by_cases later : saved < slot
        · simp_pause_eval
        · cases phase <;> simp [Phase.tag] <;> simp_pause_eval

end ButtermilkTest.ReporterPauseGate
