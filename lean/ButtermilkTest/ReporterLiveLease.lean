import Buttermilk.LeaseMatch
import Buttermilk.LongRepresentation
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

private def foundFunction (name : String) : Option IR.Function := program.functions.find? (·.name == name)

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
local elab "reporterLeaseCode" name:str : term => do
  let functionType := mkConst ``Buttermilk.IR.Function
  let code ← unsafe Meta.evalExpr (Option Buttermilk.IR.Function)
    (mkApp (mkConst ``Option [Level.zero]) functionType) (mkApp (mkConst ``foundFunction) (mkStrLit name.getString))
  let some function := code | throwError "could not find Reporter's {name.getString}"
  return toExpr function

def liveLease : IR.Function := reporterLeaseCode "liveLease"

private def leaseValidity : IR.Function := reporterLeaseCode "leaseValidity"

#guard (foundFunction "liveLease").map Lean.toExpr == some (Lean.toExpr liveLease)

private def guardProgram : IR.Program :=
  { source := "import_lease.bm", types := [], operations := [], contracts := [], values := [],
    functions := [leaseValidity, liveLease] }

#guard (foundFunction "leaseValidity").map Lean.toExpr == some (Lean.toExpr leaseValidity)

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
  `(tactic| simp [liveLease, leaseValidity, guardProgram, IR.bindNames, IR.evalBodyIR, IR.evalExpr, IR.evalArgsIR, IR.evalFieldsIR,
    IR.conditionTag, Op.test, arguments, expected, leaseValue, seconds, List.lookup, List.find?, *])

set_option maxRecDepth 2048 in
private theorem evaluate (repositoryId : String) (lastLeaseId revision : Int)
    (lease : LeaseChoice Int) (guard : WriteGuard) (now : Int) :
    let state := LeaseState.mk repositoryId lastLeaseId revision lease
    IR.evalBodyIR guardProgram 16 (IR.bindNames liveLease.params (arguments state guard now))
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
    IR.EvalBodyIR guardProgram (IR.bindNames liveLease.params (arguments state guard now))
      liveLease.steps liveLease.returnValue result ↔ result = expected state guard now := by
  have computed := evaluate state.repositoryId state.lastLeaseId state.revision state.lease guard now
  have evaluated := IR.evalBodyIR_sound guardProgram 16 _ _ _ _ computed
  constructor
  · intro run
    exact IR.evalBodyIR_det run evaluated
  · rintro rfl
    exact evaluated

deriving instance Lean.ToExpr for IR.TypeBody
deriving instance Lean.ToExpr for IR.TypeDecl
deriving instance Lean.ToExpr for IR.ValueDecl

private structure ClaimCode where
  types : List IR.TypeDecl
  values : List IR.ValueDecl
  functions : List IR.Function
  deriving Lean.ToExpr

private def claimCode : ClaimCode :=
  { types := program.types.filter fun t => t.name == "LeaseId" || t.name == "TimeCount"
    values := program.values.filter fun v => v.name == "leaseDuration" || v.name == "latestSafeTimestamp"
    functions := program.functions.filter fun f =>
      ["claimLease", "claimAvailable", "setDeadline", "withLease"].contains f.name }

-- Use the lowered declarations that this proof evaluates, keeping the same
-- representation and global values as the full Reporter program.
open Lean in
local elab "claimCodeIR" : term => do
  return toExpr (← unsafe Meta.evalExpr ClaimCode (mkConst ``ClaimCode) (mkConst ``claimCode))

private def quotedClaimCode : ClaimCode := claimCodeIR

private def claimProgram : IR.Program :=
  { source := "import_lease.bm", types := quotedClaimCode.types, operations := [], contracts := [],
    values := quotedClaimCode.values, functions := quotedClaimCode.functions }

private def claim : IR.Function := (claimProgram.functions.find? (·.name == "claimLease")).getD liveLease

#guard Lean.toExpr quotedClaimCode == Lean.toExpr claimCode

private def claimState (state : LeaseState) : Result :=
  .parts [("repositoryId", .text state.repositoryId), ("lastLeaseId", .number state.lastLeaseId),
    ("revision", .number state.revision), ("lease", leaseValue state.lease)]

private def takenOver (state : LeaseState) (now : Int) : LeaseState :=
  { state with lastLeaseId := state.lastLeaseId + 1, lease := .held (state.lastLeaseId + 1) (now + 300) }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem claimExpired (repositoryId : String) (lastId revision oldId expiry now : Int)
    (expired : expiry ≤ now) (idLower : 0 ≤ lastId) (idUpper : lastId < 9007199254740991)
    (timeLower : 0 ≤ now) (timeUpper : now ≤ 9007199254740691) :
    let state := LeaseState.mk repositoryId lastId revision (.held oldId expiry)
    IR.evalBodyIR claimProgram 32 (IR.bindNames claim.params [claimState state, seconds now])
      claim.steps claim.returnValue = some (.tag "accepted" [("state", claimState (takenOver state now))]) := by
  have idFits : (Int64.ofInt (lastId + 1)).toInt = lastId + 1 :=
    int64_represents_long (by unfold InSignedLong longMin longMax; omega)
  have timeFits : (Int64.ofInt (now + 300)).toInt = now + 300 :=
    int64_represents_long (by unfold InSignedLong longMin longMax; omega)
  have notFull : ¬ 9007199254740991 ≤ lastId := by omega
  have limit : Int.bmod 9007199254740691 Int64.size = 9007199254740691 := by decide
  rw [Int64.toInt_ofInt] at idFits timeFits
  simp [claim, claimProgram, quotedClaimCode, IR.bindNames, IR.evalBodyIR, IR.evalExpr, IR.evalFieldsIR, IR.evalArgsIR,
    IR.conditionTag, IR.Program.isLong, Op.test, Op.canEvaluate, Op.arithmetic, wrapInteger,
    claimState, takenOver, leaseValue, seconds, List.lookup, List.find?,
    expired, notFull, timeUpper, limit, idFits, timeFits]

private def guardRun (state : LeaseState) (guard : WriteGuard) (time : Int) (result : Result) : Prop :=
  IR.EvalBodyIR guardProgram (IR.bindNames liveLease.params (arguments state guard time))
    liveLease.steps liveLease.returnValue result

/-- Claiming an expired lease advances the ID. The old guard fails on the new
state. The matching new guard works before the new expiry and fails at expiry. -/
theorem expired_takeover (repositoryId : String) (lastId revision oldId expiry now : Int)
    (expired : expiry ≤ now) (issued : oldId ≤ lastId)
    (idLower : 0 ≤ lastId) (idUpper : lastId < 9007199254740991)
    (timeLower : 0 ≤ now) (timeUpper : now ≤ 9007199254740691) :
    let state := LeaseState.mk repositoryId lastId revision (.held oldId expiry)
    let next := takenOver state now
    let oldGuard := WriteGuard.mk repositoryId oldId revision
    let newGuard := WriteGuard.mk repositoryId (lastId + 1) revision
    IR.EvalBodyIR claimProgram (IR.bindNames claim.params [claimState state, seconds now])
      claim.steps claim.returnValue (.tag "accepted" [("state", claimState next)]) ∧
    (∀ time result, guardRun next oldGuard time result ↔ result = leaseValue .noLease) ∧
    (∀ time result, time < now + 300 → (guardRun next newGuard time result ↔ result = leaseValue next.lease)) ∧
    (∀ result, guardRun next newGuard (now + 300) result ↔ result = leaseValue .noLease) := by
  dsimp only
  have different : oldId ≠ lastId + 1 := by omega
  refine ⟨IR.evalBodyIR_sound claimProgram 32 _ _ _ _
    (claimExpired repositoryId lastId revision oldId expiry now expired idLower idUpper timeLower timeUpper),
    ?_, ?_, ?_⟩
  · intro time result
    rw [guardRun, liveLease_correct]
    simp [expected, takenOver, different]
  · intro time result live
    rw [guardRun, liveLease_correct]
    simp [expected, takenOver, live]
  · intro result
    rw [guardRun, liveLease_correct]
    simp [expected, takenOver]

end ButtermilkTest.ReporterLiveLease
