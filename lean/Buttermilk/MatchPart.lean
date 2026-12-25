import Buttermilk.PredicateLambda
import Buttermilk.Error

/-!
# Matching on a part

`match task.state { … }` binds `task.state` to a local value and matches that name.
`File.resolve` writes the binding, so the checker, the verifier, the evaluator and the
IR each see a match on a name. This module chooses the local value's name, and gives
an error about it the words the program has (notebook: reference/match#matching-on-a-part).
-/

namespace Buttermilk

private def written (includeReads : Bool) (name : Name) : List (Name × Option Value) :=
  if includeReads then [(name, none)] else []

mutual
/-- The names a value binds and, when making a fresh name, the heads it reads. -/
private def Value.bound (includeReads : Bool) : Value → List (Name × Option Value)
  | .decimal .. | .number .. | .text .. => []
  | .path head _ => if includeReads then [(head, none)] else []
  | .parts fields _ => Value.boundInFields includeReads fields
  | .tag tagName fields => written includeReads tagName ++ Value.boundInFields includeReads fields
  | .binary _ left right | .range left right _ | .listAppend left right _ _ =>
    left.bound includeReads ++ right.bound includeReads
  | .call name arguments => written includeReads name ++ Value.boundInList includeReads arguments
  | .list arguments _ => Value.boundInList includeReads arguments
  | .method target _ arguments _ => target.bound includeReads ++ Value.boundInList includeReads arguments
  | .convert type value => written includeReads type ++ value.bound includeReads
  | .forValue item collection _ accumulator initial body _ =>
    (item, none) :: (accumulator, none) :: collection.bound includeReads ++ initial.bound includeReads ++
      Value.boundInBranch includeReads body
  | .ifValue _ left right _ yes no _ =>
    left.bound includeReads ++ right.bound includeReads ++
      Value.boundInBranch includeReads yes ++ Value.boundInBranch includeReads no
  | .matchValue subject _ arms _ =>
    (if includeReads then [(subject, none)] else []) ++ Value.boundInArms includeReads arms
  | .matchCall name args arms _ =>
    written includeReads name ++ Value.boundInList includeReads args ++ Value.boundInArms includeReads arms

private def Value.boundInFields (includeReads : Bool) : List (Name × Value) → List (Name × Option Value)
  | [] => []
  | (_, value) :: rest => value.bound includeReads ++ Value.boundInFields includeReads rest

private def Value.boundInList (includeReads : Bool) : List Value → List (Name × Option Value)
  | [] => []
  | value :: rest => value.bound includeReads ++ Value.boundInList includeReads rest

private def Value.boundInBranch (includeReads : Bool) : ConditionalBranch Value → List (Name × Option Value)
  | ⟨none, value⟩ => value.bound includeReads
  | ⟨some steps, value⟩ => Value.boundInSteps includeReads steps ++ value.bound includeReads

private def Value.boundInArms (includeReads : Bool) : List (MatchArm Value) → List (Name × Option Value)
  | [] => []
  | ⟨tagName, none, value⟩ :: rest => written includeReads tagName ++ value.bound includeReads ++ Value.boundInArms includeReads rest
  | ⟨tagName, some steps, value⟩ :: rest =>
    written includeReads tagName ++ Value.boundInSteps includeReads steps ++ value.bound includeReads ++
      Value.boundInArms includeReads rest

/-- The names steps bind, and those bound inside their values. -/
private def Value.boundInSteps (includeReads : Bool) : List (StepOf Value) → List (Name × Option Value)
  | [] => []
  | .bind name type value :: rest =>
    (name, some value) :: written includeReads type ++ value.bound includeReads ++ Value.boundInSteps includeReads rest
  | .ask name type _ _ arguments :: rest =>
    (name, none) :: written includeReads type ++ Value.boundInList includeReads arguments ++ Value.boundInSteps includeReads rest
  | .call _ _ arguments :: rest => Value.boundInList includeReads arguments ++ Value.boundInSteps includeReads rest
end

private def FnDecl.localNames (f : FnDecl) (includeReads : Bool) : List (Name × Option Value) :=
  Value.boundInSteps includeReads f.steps ++ f.returnValue.bound includeReads

/-- Every name a function binds, each with the value a `let` gives it. -/
def FnDecl.bound (f : FnDecl) : List (Name × Option Value) := f.localNames false

/-- A new local name differs from the names the file declares, binds or reads,
including the value name a target can give a platform. -/
def File.takenNames (file : File) : List String :=
  let parts := fun (ps : List PartDecl) => ps.flatMap fun p => [p.name.text, p.type.text]
  let params := fun (ps : List ParamDecl) => ps.flatMap fun p => [p.name.text, p.type.text]
  let types := file.types.flatMap fun t => t.name.text :: match t.body with
    | .parts ps => parts ps
    | .choices cs => cs.flatMap fun c => c.tag.text :: parts c.parts
    | .list item _ | .range item => [item.text]
    | body => body.predicateItem?.toList.map (·.text)
  let platforms := file.platforms.flatMap fun p =>
    p.name.text :: p.ops.flatMap fun o => o.name.text :: o.result.text :: params o.params
  let functions := file.fns.flatMap fun f =>
    f.name.text.splitOn "." ++ [f.result.text] ++ params f.params ++ (f.localNames true).map (·.1.text)
  let values := file.values.flatMap fun v => v.name.text :: v.type.text :: (v.value.bound true).map (·.1.text)
  let operations := file.ops.flatMap fun o => o.type.text :: match o.form with
    | .short _ => []
    | .defined _ a b body => a.text :: b.text :: (body.bound true).map (·.1.text)
  let tests := file.tests.flatMap fun t => t.lines.flatMap fun
    | .bind name type value => name.text :: type.text :: (value.bound true).map (·.1.text)
    | .run name args => name.text :: (Value.boundInList true args).map (·.1.text)
    | .answer _ _ args value => (Value.boundInList true (value :: args)).map (·.1.text)
  let names := types ++ platforms ++ functions ++ values ++ operations ++ tests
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
