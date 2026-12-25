import Buttermilk.Value

/-! A typed count gives the length of a named list the integer type chosen by
the caller. Lower it to a literal only when the source establishes the exact
length, keeping the evaluation of the list in its original place. -/

namespace Buttermilk

def countName : String := "count"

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
