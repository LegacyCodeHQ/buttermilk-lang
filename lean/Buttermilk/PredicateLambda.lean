import Buttermilk.File

/-! A predicate is a typed, pure condition whose parameter is in scope only
inside that condition. -/

namespace Buttermilk

/-- A reader-only call marker. No source function can declare this name. -/
def predicateLambdaName : String := "#predicate"

def predicateLambda (param type : Name) (condition : IfCondition) (position : Position) : Value :=
  .call ⟨predicateLambdaName, position⟩ [.path param [], .path type [], condition.value]

/-- The source representation of a named predicate before closure conversion. -/
def predicateBody (item : Name) : TypeBody :=
  .stored { item with text := "#predicate:" ++ item.text }

def TypeBody.predicateItem? : TypeBody → Option Name
  | .stored name =>
    if name.text.startsWith "#predicate:" then
      some { name with text := (name.text.drop "#predicate:".length).toString }
    else none
  | _ => none

/-- A predicate application in a condition, represented before its operand is typed. -/
def predicateCondition (call : Value) : IfCondition :=
  .compare ⟨.greater, call.position, false⟩ (.call ⟨"#predicateTest", call.position⟩ [call])
    (.number "0" call.position)

mutual
/-- An inline condition can read captured values, including platform results
already obtained by the enclosing function. It cannot ask the platform itself. -/
def Value.platformFree : Value → Bool
  | .parts fields _ | .tag _ fields => fieldsPlatformFree fields
  | .binary _ left right | .range left right _ | .listAppend left right _ _ =>
    left.platformFree && right.platformFree
  | .call _ arguments | .list arguments _ => valuesPlatformFree arguments
  | .method target _ arguments _ => target.platformFree && valuesPlatformFree arguments
  | .matchValue _ _ arms _ => armsPlatformFree arms
  | .matchCall _ arguments arms _ => valuesPlatformFree arguments && armsPlatformFree arms
  | .ifValue _ left right _ yes no _ =>
    left.platformFree && right.platformFree && branchPlatformFree yes && branchPlatformFree no
  | .forValue _ collection _ _ initial body _ =>
    collection.platformFree && initial.platformFree && branchPlatformFree body
  | .convert _ value => value.platformFree
  | _ => true

private def valuesPlatformFree : List Value → Bool
  | [] => true
  | value :: rest => value.platformFree && valuesPlatformFree rest

private def fieldsPlatformFree : List (Name × Value) → Bool
  | [] => true
  | (_, value) :: rest => value.platformFree && fieldsPlatformFree rest

private def armsPlatformFree : List (MatchArm Value) → Bool
  | [] => true
  | ⟨_, steps, value⟩ :: rest =>
    stepsPlatformFree steps && value.platformFree && armsPlatformFree rest

private def branchPlatformFree : ConditionalBranch Value → Bool
  | ⟨steps, value⟩ => stepsPlatformFree steps && value.platformFree

private def stepsPlatformFree : Option (List Step) → Bool
  | none => true
  | some steps => platformFreeSteps steps

private def platformFreeSteps : List Step → Bool
  | [] => true
  | .bind _ _ value :: rest => value.platformFree && platformFreeSteps rest
  | _ => false
end

end Buttermilk
