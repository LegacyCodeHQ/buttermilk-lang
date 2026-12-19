import Buttermilk.Bounds

namespace Buttermilk.Verification

inductive Outcome where
  | proved (evidence : Evidence)
  | failed (error : Error)
  deriving Repr

def Outcome.error? : Outcome → Option Error
  | .proved _ => none
  | .failed e => some e

inductive CheckKind where
  | requiresAtCall
  | ensures
  deriving DecidableEq, Repr

/-- The clause and the place where its obligation was checked. -/
structure Check where
  kind : CheckKind
  function : String
  clause : Predicate
  position : Position
  outcome : Outcome
  deriving Repr

def Check.error? (c : Check) : Option Error := c.outcome.error?

/-- A bare local name evaluates to its binding when it cannot name a tag. -/
theorem evaluatedBoundName {file : File} {withMatch : Bool} {env : Env}
    {name : Name} {ty : String} {actual expected : Result}
    (noTag : choiceOf? file ty name.text = none) (lookup : env.lookup name.text = some expected)
    (ev : SourceEvaluates file withMatch env (.path name []) ty actual) : actual = expected := by
  cases ev with
  | tagAlone tag => rw [noTag] at tag; contradiction
  | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
  | param _ found projected _ =>
    rw [lookup] at found
    cases found
    simpa [Result.project] using projected.symm

end Buttermilk.Verification
