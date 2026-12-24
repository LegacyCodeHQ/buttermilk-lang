import Buttermilk.File
import Buttermilk.Error

/-!
# Matching on a part

`match task.state { … }` binds `task.state` to a local value and matches that name.
`File.resolve` writes the binding, so the checker, the verifier, the evaluator and the
IR each see a match on a name. This module chooses the local value's name, and gives
an error about it the words the program has (notebook: reference/match#matching-on-a-part).
-/

namespace Buttermilk

mutual
/-- Every name a value's blocks and folds bind, each with the value a `let` gives it. -/
def Value.bound : Value → List (Name × Option Value)
  | .decimal .. | .number .. | .text .. | .path .. => []
  | .parts fields _ | .tag _ fields => Value.boundInFields fields
  | .binary _ left right | .range left right _ | .listAppend left right _ _ => left.bound ++ right.bound
  | .call _ arguments | .list arguments _ => Value.boundInList arguments
  | .method target _ arguments _ => target.bound ++ Value.boundInList arguments
  | .convert _ value => value.bound
  | .forValue item collection _ accumulator initial body _ =>
    (item, none) :: (accumulator, none) :: collection.bound ++ initial.bound ++ Value.boundInBranch body
  | .ifValue _ left right _ yes no _ =>
    left.bound ++ right.bound ++ Value.boundInBranch yes ++ Value.boundInBranch no
  | .matchValue _ _ arms _ => Value.boundInArms arms

def Value.boundInFields : List (Name × Value) → List (Name × Option Value)
  | [] => []
  | (_, value) :: rest => value.bound ++ Value.boundInFields rest

def Value.boundInList : List Value → List (Name × Option Value)
  | [] => []
  | value :: rest => value.bound ++ Value.boundInList rest

def Value.boundInBranch : ConditionalBranch Value → List (Name × Option Value)
  | ⟨none, value⟩ => value.bound
  | ⟨some steps, value⟩ => Value.boundInSteps steps ++ value.bound

def Value.boundInArms : List (MatchArm Value) → List (Name × Option Value)
  | [] => []
  | ⟨_, none, value⟩ :: rest => value.bound ++ Value.boundInArms rest
  | ⟨_, some steps, value⟩ :: rest => Value.boundInSteps steps ++ value.bound ++ Value.boundInArms rest

/-- The names steps bind, and those bound inside their values. -/
def Value.boundInSteps : List (StepOf Value) → List (Name × Option Value)
  | [] => []
  | .bind name _ value :: rest => (name, some value) :: value.bound ++ Value.boundInSteps rest
  | .ask name _ _ _ arguments :: rest =>
    (name, none) :: Value.boundInList arguments ++ Value.boundInSteps rest
  | .call _ _ arguments :: rest => Value.boundInList arguments ++ Value.boundInSteps rest
end

/-- Every name a function binds, each with the value a `let` gives it. -/
def FnDecl.bound (f : FnDecl) : List (Name × Option Value) :=
  Value.boundInSteps f.steps ++ f.returnValue.bound

/-- The words a new local value's name must differ from: every name the file declares or
binds, and each as a value's name, since a target can name a value for a platform. -/
def File.takenNames (file : File) : List String :=
  let parts := fun (ps : List PartDecl) => ps.map (·.name.text)
  let params := fun (ps : List ParamDecl) => ps.map (·.name.text)
  let types := file.types.flatMap fun t => t.name.text :: match t.body with
    | .parts ps => parts ps
    | .choices cs => cs.flatMap fun c => c.tag.text :: parts c.parts
    | _ => []
  let platforms := file.platforms.flatMap fun p =>
    p.name.text :: p.ops.flatMap fun o => o.name.text :: params o.params
  let functions := file.fns.flatMap fun f =>
    f.name.text.splitOn "." ++ params f.params ++ f.bound.map (·.1.text)
  let names := types ++ platforms ++ functions ++ file.values.map (·.name.text)
  names ++ names.map String.decapitalize

/-- A name for the value `head.parts` leads to that no taken name equals: `taskState` for
`task.state`, or `taskState2` when `taskState` is taken. -/
def matchedName (taken : List String) (head : Name) (parts : List Name) : Name :=
  let base := parts.foldl (fun name part => name ++ part.text.capitalize) head.text
  let numbered := (List.range (taken.length + 1)).map fun n => s!"{base}{n + 2}"
  ⟨((base :: numbered).find? (!taken.contains ·)).getD base, head.position⟩

/-- Text with each whole word that names one of these values replaced by its parts. -/
private def withParts (matched : List (String × String)) (text : String) : String :=
  let word := fun (letters : List Char) =>
    let name := String.ofList letters.reverse
    (matched.lookup name).getD name
  let (done, last) := text.toList.foldl (fun (done, letters) c =>
    if c.isAlphanum || c == '_' then (done, c :: letters) else (done ++ word letters ++ c.toString, []))
    ("", [])
  done ++ word last

/-- The local values `File.resolve` bound for a match on parts, each with the parts as
written. Such a value's name is where its path starts, where no written `let` can be;
a declaration of another file has no positions to tell by (line 0). -/
def File.matchedParts (file : File) : List (String × String) :=
  (file.fns.flatMap FnDecl.bound).foldl (fun matched => fun
    | (name, some (.path head parts)) =>
      if name.position == head.position && name.position.line != 0 && !parts.isEmpty then
        (name.text, withParts matched (".".intercalate ((head :: parts).map (·.text)))) :: matched
      else matched
    | _ => matched) []

/-- An error about a file, naming the parts a match was written on and never the local
value they are bound to. -/
def File.asWritten (file : File) (error : Error) : Error :=
  match file.matchedParts with
  | [] => error
  | matched =>
    let found := match error.found with
      | .text written => .text (withParts matched written)
      | found => found
    { error with message := withParts matched error.message, fix := withParts matched error.fix, found }

end Buttermilk
