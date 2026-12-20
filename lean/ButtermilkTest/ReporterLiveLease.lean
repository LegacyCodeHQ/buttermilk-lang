import Buttermilk.LeaseMatch
import ButtermilkText.Command
import Lean

/-!
# Reporter's live lease decision

The guard returns the original held lease exactly when the identity fields
match and the current time is before expiry. The proof uses the function
lowered from the Reporter source included below.
-/

namespace ButtermilkTest.ReporterLiveLease

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/Reporter/import_lease.bm"

private def dependencies : List (String × String) :=
  [("utc_day", include_str "../../targets/conformance/Reporter/utc_day.bm"),
   ("refresh_schedule", include_str "../../targets/conformance/Reporter/refresh_schedule.bm"),
   ("deduplicate_commits", include_str "../../targets/conformance/Reporter/deduplicate_commits.bm")]

#guard (checkCommand "import_lease.bm" source dependencies).exit == 0

def program : IR.Program :=
  match readProgram source dependencies with
  | .ok file => IR.lowerSource "import_lease.bm" file.forIR
  | .error _ => { source := "import_lease.bm", types := [], operations := [],
                  contracts := [], values := [], functions := [] }

private def foundFunction : Option IR.Function := program.functions.find? (·.name == "liveLease")

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for IR.At
deriving instance Lean.ToExpr for IR.RefKind
deriving instance Lean.ToExpr for IR.OpKind
deriving instance Lean.ToExpr for IR.Expr
deriving instance Lean.ToExpr for IR.Step
deriving instance Lean.ToExpr for IR.Function

-- Quote the closed function once, so symbolic evaluation can reduce its
-- branches without unfolding the reader and lowering passes for every case.
open Lean in
local elab "liveLeaseCode" : term => do
  let functionType := mkConst ``Buttermilk.IR.Function
  let code ← unsafe Meta.evalExpr (Option Buttermilk.IR.Function)
    (mkApp (mkConst ``Option [Level.zero]) functionType) (mkConst ``foundFunction)
  let some function := code | throwError "could not find Reporter's liveLease"
  return toExpr function

def liveLease : IR.Function := liveLeaseCode

#guard foundFunction.map Lean.toExpr == some (Lean.toExpr liveLease)

structure LeaseState where
  repositoryId : String
  lastLeaseId : Int
  revision : Int
  lease : LeaseChoice Int

structure WriteGuard where
  repositoryId : String
  leaseId : Int
  revision : Int

private def seconds (value : Int) : Result := .parts [("value", .number value)]

private def leaseValue : LeaseChoice Int → Result
  | .noLease => .tag "noLease" []
  | .held id expiresAt => .tag "held" [("id", .number id), ("expiresAt", seconds expiresAt)]

def arguments (state : LeaseState) (guard : WriteGuard) (now : Int) : List Result :=
  [.parts [("repositoryId", .text state.repositoryId), ("lastLeaseId", .number state.lastLeaseId),
      ("revision", .number state.revision), ("lease", leaseValue state.lease)],
   .parts [("repositoryId", .text guard.repositoryId), ("leaseId", .number guard.leaseId),
      ("revision", .number guard.revision)],
   seconds now]

/-- The lease is live only with a matching guard and before expiry. -/
def expected (state : LeaseState) (guard : WriteGuard) (now : Int) : Result :=
  match state.lease with
  | .noLease => leaseValue .noLease
  | .held id expiry =>
    if guard.repositoryId = state.repositoryId ∧ guard.revision = state.revision ∧
        guard.leaseId = id ∧ now < expiry then
      leaseValue state.lease
    else
      leaseValue .noLease

local macro "simp_lease_eval" : tactic =>
  `(tactic| simp [liveLease, IR.bindNames, IR.evalBodyIR, IR.evalExpr, IR.evalFieldsIR,
    IR.conditionTag, Op.test, arguments, expected, leaseValue, seconds, List.lookup, List.find?, *])

set_option maxRecDepth 2048 in
private theorem evaluate (repositoryId : String) (lastLeaseId revision : Int)
    (lease : LeaseChoice Int) (guard : WriteGuard) (now : Int) :
    let state := LeaseState.mk repositoryId lastLeaseId revision lease
    IR.evalBodyIR program 8 (IR.bindNames liveLease.params (arguments state guard now))
      liveLease.steps liveLease.returnValue = some (expected state guard now) := by
  cases lease with
  | noLease => simp_lease_eval
  | held id expiry =>
    by_cases repo : guard.repositoryId = repositoryId
    case pos =>
      rcases Int.lt_trichotomy guard.revision revision with earlier | sameRevision | later
      · have mismatch : guard.revision ≠ revision := Int.ne_of_lt earlier
        simp_lease_eval
      · rcases Int.lt_trichotomy guard.leaseId id with older | sameId | newer
        · have mismatch : guard.leaseId ≠ id := Int.ne_of_lt older
          simp_lease_eval
        · by_cases current : now < expiry
          · have unexpired : ¬ expiry ≤ now := by omega
            simp_lease_eval
          · have expired : expiry ≤ now := by omega
            simp_lease_eval
        · have notOlder : ¬ guard.leaseId < id := by omega
          have mismatch : guard.leaseId ≠ id := Ne.symm (Int.ne_of_lt newer)
          simp_lease_eval
      · have notEarlier : ¬ guard.revision < revision := by omega
        have mismatch : guard.revision ≠ revision := Ne.symm (Int.ne_of_lt later)
        simp_lease_eval
    case neg => simp_lease_eval

/-- The actual lowered function gives exactly the result prescribed by the
lease rule, for all states, guards, and times. -/
theorem liveLease_correct (state : LeaseState) (guard : WriteGuard) (now : Int) (result : Result) :
    IR.EvalBodyIR program (IR.bindNames liveLease.params (arguments state guard now))
      liveLease.steps liveLease.returnValue result ↔ result = expected state guard now := by
  have computed := evaluate state.repositoryId state.lastLeaseId state.revision state.lease guard now
  have evaluated := IR.evalBodyIR_sound program 8 _ _ _ _ computed
  constructor
  · intro run
    exact IR.evalBodyIR_det run evaluated
  · rintro rfl
    exact evaluated

end ButtermilkTest.ReporterLiveLease
