import Buttermilk.Bounds

namespace Buttermilk.Verification

/-- The evidence is an interval, or only a lower bound from a forwarded clause. -/
structure Evidence where
  lo : Int
  hi : Option Int
  deriving Repr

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

end Buttermilk.Verification
