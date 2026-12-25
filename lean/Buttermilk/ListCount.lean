import Buttermilk.Value

/-! A typed count gives the length of a named list the integer type chosen by
the caller. An exact length can lower to a literal. A length established by a
bounded list type is read at runtime. -/

namespace Buttermilk

def countName : String := "count"

/-- This projection is only written by the resolver. A source name cannot contain spaces. -/
def countPartPrefix : String := "#typed count "

def countPartType? (part : String) : Option String :=
  if part.startsWith countPartPrefix then some (part.drop countPartPrefix.length).toString else none

@[simp] theorem countPartType_first : countPartType? "first" = none := by decide

def isCountPart (part : String) : Bool := (countPartType? part).isSome

/-- The reader's encoding of the result type and argument of a typed count. -/
def typedCount (resultType : Name) (argument : Value) (position : Position) : Value :=
  .call ⟨"#typed count", position⟩ [.path resultType [], argument]

def invalidCount (position : Position) (message : String) : Value :=
  .call ⟨"#invalid count " ++ message, position⟩ []

def countErrorMessage? (name : String) : Option String :=
  if name.startsWith "#invalid count " then some (name.drop "#invalid count ".length).toString else none

/-- The exact length of a list whose construction or immutable binding establishes it. -/
def Value.knownListLength (known : String → Option Nat) : Value → Option Nat
  | .list items _ => some items.length
  | .path name [] => known name.text
  | .listAppend target _ _ _ => (target.knownListLength known).map Nat.succ
  | _ => none

end Buttermilk
