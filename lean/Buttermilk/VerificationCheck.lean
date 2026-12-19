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

/-- Find the expression returned directly or through a single local binding. -/
def returnedInitializer (file : File) (ty : String) : List Step → Value → Option Value
  | [], v => some v
  | [.bind name t initializer], .path returned [] =>
    if returned.text == name.text && t.text == ty &&
        (choiceOf? file ty returned.text).isNone then some initializer else none
  | _, _ => none

/-- Returning the bound name returns its initializer evaluated in the original scope. -/
theorem returnedInitializer_sound {file : File} {ty : String} {steps : List Step} {ret v : Value}
    {withMatch : Bool} {env : Env} {r : Result}
    (found : returnedInitializer file ty steps ret = some v)
    (ev : SourceEvaluatesBody file withMatch env steps ret ty r) :
    SourceEvaluates file withMatch env v ty r := by
  cases ev with
  | ret evaluated =>
    simp [returnedInitializer] at found
    cases found
    exact evaluated
  | @bind _ name t initializer rest returned _ value _ init tail =>
    cases tail with
    | bind => simp [returnedInitializer] at found
    | ret evaluated =>
      cases ret <;> try simp [returnedInitializer] at found
      case path head parts =>
        cases parts with
        | cons first rest => simp [returnedInitializer] at found
        | nil =>
          simp [returnedInitializer] at found
          obtain ⟨⟨⟨alias, sameType⟩, noTag⟩, equal⟩ := found
          cases equal
          have same := evaluatedBoundName (expected := value) noTag (by simp [alias]) evaluated
          cases same
          simpa [sameType] using init


end Buttermilk.Verification
