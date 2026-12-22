import ButtermilkText.Command
import Lean

/-!
# Reporter's installation access

The installation's access phase determines whether synchronization is allowed.
For the same installation, observing suspension blocks synchronization;
restoration waits for verification, and verification then permits it.
-/

namespace ButtermilkTest.ReporterInstallationAccess

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/Reporter/installation_access.bm"

private def dependencies : List (String × String) :=
  [("refresh_schedule", include_str "../../targets/conformance/Reporter/refresh_schedule.bm"),
   ("utc_day", include_str "../../targets/conformance/Reporter/utc_day.bm"),
   ("deduplicate_commits", include_str "../../targets/conformance/Reporter/deduplicate_commits.bm")]

#guard (checkCommand "installation_access.bm" source dependencies).exit == 0

private def code : List IR.Function :=
  match readProgram source dependencies with
  | .ok file => (IR.lowerSource "installation_access.bm" file.forIR).functions.filter
      fun f => ["phaseAfter", "applyInstallationEvent", "observeInstallation", "syncForPhase", "decideSync", "allowsSync"].contains f.name
  | .error _ => []

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for IR.At
deriving instance Lean.ToExpr for IR.RefKind
deriving instance Lean.ToExpr for IR.OpKind
deriving instance Lean.ToExpr for IR.Expr
deriving instance Lean.ToExpr for IR.Step
deriving instance Lean.ToExpr for IR.Function

open Lean in
local elab "installationCodeIR" : term => do
  let functions ← unsafe Meta.evalExpr (List IR.Function) (mkApp (mkConst ``List [Level.zero])
    (mkConst ``Buttermilk.IR.Function)) (mkConst ``code)
  if functions.length != 6 then throwError "could not find all of Reporter's access functions"
  return toExpr functions

private def functions : List IR.Function := installationCodeIR

#guard Lean.toExpr functions == Lean.toExpr code

private def program : IR.Program :=
  { source := "installation_access.bm", types := [], operations := [], contracts := [], values := [], functions }

private def eval (name : String) (args : List Result) : Option Result :=
  (program.functions.find? (·.name == name)).bind fun f =>
    IR.evalBodyIR program 32 (IR.bindNames f.params args) f.steps f.returnValue

inductive Phase where
  | active | suspended | awaitingVerification

def Phase.tag : Phase → String
  | .active => "active"
  | .suspended => "suspended"
  | .awaitingVerification => "awaitingVerification"

inductive Event where
  | suspended | unsuspended | verified

private def Event.tag : Event → String
  | .suspended => "suspendAccess"
  | .unsuspended => "restoreAccess"
  | .verified => "verifyAccess"

private def state (installation : String) (phase : Phase) : Result :=
  .parts [("installationId", .text installation), ("phase", .tag phase.tag [])]

private def observe (installation : String) (phase : Phase) (event : Event) : Option Result :=
  eval "observeInstallation" [state installation phase, .text installation, .tag event.tag []]

private def allows (installation : String) (access : Result) : Option Result :=
  eval "allowsSync" [.tag "accessRecord" [("state", access)], .text installation]

private def syncAfter (installation : String) (phase : Phase) (event : Event) : Option Result :=
  (observe installation phase event).bind (allows installation)

local macro "simp_access_eval" : tactic =>
  `(tactic| simp [observe, allows, state, Phase.tag, Event.tag, eval, program, functions,
    IR.bindNames, IR.evalBodyIR, IR.evalExpr, IR.evalArgsIR, IR.evalFieldsIR,
    IR.conditionTag, Op.test, beq_self_eq_true, List.lookup, List.find?])

set_option maxRecDepth 4096 in
theorem suspension_blocks_sync (installation : String) (phase : Phase) :
    syncAfter installation phase .suspended = some (.tag "syncBlocked" []) := by
  have observed : observe installation phase .suspended = some (state installation .suspended) := by
    cases phase <;> simp_access_eval
  rw [syncAfter, observed, Option.bind_some]
  simp_access_eval

set_option maxRecDepth 4096 in
theorem unsuspend_waits_for_verification (installation : String) :
    syncAfter installation .suspended .unsuspended = some (.tag "syncBlocked" []) := by
  have observed : observe installation .suspended .unsuspended = some (state installation .awaitingVerification) := by
    simp_access_eval
  rw [syncAfter, observed, Option.bind_some]
  simp_access_eval

set_option maxRecDepth 4096 in
theorem verified_access_enables_sync (installation : String) :
    syncAfter installation .awaitingVerification .verified = some (.tag "syncAllowed" []) := by
  have observed : observe installation .awaitingVerification .verified = some (state installation .active) := by
    simp_access_eval
  rw [syncAfter, observed, Option.bind_some]
  simp_access_eval

set_option maxRecDepth 4096 in
theorem unrelated_installation_event_preserves_access (installation other : String)
    (phase : Phase) (event : Event) (different : installation ≠ other) :
    eval "observeInstallation" [state installation phase, .text other, .tag event.tag []] =
      some (state installation phase) := by
  simp [state, eval, program, functions, IR.bindNames, IR.evalBodyIR, IR.evalExpr, IR.evalArgsIR,
    IR.conditionTag, Op.test, beq_eq_false_iff_ne.mpr different, List.lookup, List.find?]

end ButtermilkTest.ReporterInstallationAccess
