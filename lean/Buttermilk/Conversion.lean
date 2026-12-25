import Buttermilk.Valid
import Buttermilk.Error

/-!
# Unwrapping and conversions

A function names the types it unwraps, `unwraps Minute, SlotLength`. A conversion,
`Minute(minute / length * length)`, gives a number of a type's primitive the type.
Inside it, a name, a part or a call of a type the function unwraps is its stored
number (notebook: reference/conversions).

The checker reads what is inside each conversion: which values may be there (W4),
and that each is stored as the conversion's primitive (W3). This module checks
the function around them: that `unwraps` names types stored as `int` or `long`,
each once (W1); that each conversion names a type the function unwraps (W2); that
each value read inside one has a type it unwraps (W3); and that each type it
unwraps is used (U15). Proving that a conversion lands in its type's range is
verification (K8).
-/

namespace Buttermilk

/-- What a function's body does with the types it may unwrap. -/
inductive Unwrapping where
  /-- A conversion into a type, `Minute(…)`, at the type's name. -/
  | converts (type : Name)
  /-- A value of a type read inside a conversion, at the name that reads it. -/
  | reads (type : String) (at_ : Name)

mutual
/-- What a value does with unwrapped types, outside any conversion, given the type
it must have and the names in scope. -/
def Value.unwrappings (file : File) (scope : ValueScope) : Value → String → List Unwrapping
  | .decimal .., _ | .number .., _ | .text .., _ | .path .., _ => []
  | .parts fields _, type => Value.fieldUnwrappings file scope fields (file.partTypes type)
  | .tag tg fields, type => Value.fieldUnwrappings file scope fields (file.choicePartTypes type tg.text)
  | .binary _ left right, type =>
    Value.unwrappings file scope left type ++ Value.unwrappings file scope right type
  | .call fn arguments, _ | .matchCall fn arguments _ _, _ => Value.argUnwrappings file scope arguments (file.paramTypes fn.text)
  | .range left right _, type =>
    let item := (file.rangeItem? type).getD ""
    Value.unwrappings file scope left item ++ Value.unwrappings file scope right item
  | .list items _, type =>
    Value.argUnwrappings file scope items (items.map fun _ => (file.listItem? type).getD "")
  | .listAppend target item _ receiver, _ =>
    Value.unwrappings file scope target receiver ++
      Value.unwrappings file scope item ((file.listItem? receiver).getD "")
  | .method target fn arguments receiver, _ =>
    Value.unwrappings file scope target receiver ++
      Value.argUnwrappings file scope arguments ((file.paramTypes (methodKey receiver fn.text)).drop 1)
  | .forValue item collection collectionType accumulator initial body _, type =>
    let itemType := (file.iterationItem? collectionType).getD ""
    Value.unwrappings file scope collection collectionType ++ Value.unwrappings file scope initial type ++
      Value.branchUnwrappings file ((scope.bind item.text itemType).bind accumulator.text type) body type
  | .ifValue _ left right operandType yes no _, type =>
    Value.unwrappings file scope left operandType ++ Value.unwrappings file scope right operandType ++
      Value.branchUnwrappings file scope yes type ++ Value.branchUnwrappings file scope no type
  | .matchValue subject _ arms _, type => Value.armUnwrappings file scope subject type arms
  | .convert target value, _ =>
    if (file.listItem? target.text).isSome then Value.unwrappings file scope value target.text
    else .converts target :: Value.insideUnwrappings file scope value
termination_by value _ => (sizeOf value, 0)

/-- What a value inside a conversion reads: each name, part and call, by its type,
and each conversion inside it. -/
def Value.insideUnwrappings (file : File) (scope : ValueScope) : Value → List Unwrapping
  | .path head parts =>
    match scope.typeOf? file (.path head parts) with
    | some type => [.reads type head]
    | none => []
  | .call fn arguments =>
    ((file.fnNamed? fn.text).map fun f => Unwrapping.reads f.result.text fn).toList ++
      Value.argUnwrappings file scope arguments (file.paramTypes fn.text)
  | .binary _ left right =>
    Value.insideUnwrappings file scope left ++ Value.insideUnwrappings file scope right
  | .convert target value => .converts target :: Value.insideUnwrappings file scope value
  | _ => []
termination_by value => (sizeOf value, 0)

/-- A conditional branch, in its own block scope. -/
def Value.branchUnwrappings (file : File) (scope : ValueScope) :
    ConditionalBranch Value → String → List Unwrapping
  | ⟨none, value⟩, type => Value.unwrappings file scope value type
  | ⟨some steps, value⟩, type =>
    let (found, out) := stepsUnwrappings file scope steps
    found ++ Value.unwrappings file out value type
termination_by branch _ => (sizeOf branch, 0)

/-- Each arm, in a scope local to it. -/
def Value.armUnwrappings (file : File) (scope : ValueScope) (subject : Name) (type : String) :
    List (MatchArm Value) → List Unwrapping
  | [] => []
  | ⟨armTag, none, result⟩ :: arms =>
    Value.unwrappings file (scope.select file subject armTag) result type ++
      Value.armUnwrappings file scope subject type arms
  | ⟨armTag, some steps, result⟩ :: arms =>
    let (found, out) := stepsUnwrappings file (scope.select file subject armTag) steps
    found ++ Value.unwrappings file out result type ++ Value.armUnwrappings file scope subject type arms
termination_by arms => (sizeOf arms, 0)

/-- Given parts, each at the type of the part in its place. -/
def Value.fieldUnwrappings (file : File) (scope : ValueScope) :
    List (Name × Value) → List String → List Unwrapping
  | [], _ => []
  | (_, value) :: fields, type :: types =>
    Value.unwrappings file scope value type ++ Value.fieldUnwrappings file scope fields types
  | (_, value) :: fields, [] =>
    Value.unwrappings file scope value "" ++ Value.fieldUnwrappings file scope fields []
termination_by fields _ => (sizeOf fields, 0)

/-- A call's values, each at its parameter's type. -/
def Value.argUnwrappings (file : File) (scope : ValueScope) : List Value → List String → List Unwrapping
  | [], _ => []
  | value :: values, type :: types =>
    Value.unwrappings file scope value type ++ Value.argUnwrappings file scope values types
  | value :: values, [] =>
    Value.unwrappings file scope value "" ++ Value.argUnwrappings file scope values []
termination_by values _ => (sizeOf values, 0)

/-- What steps do, and the scope they leave for the value after them. -/
def stepsUnwrappings (file : File) (scope : ValueScope) : List Step → List Unwrapping × ValueScope
  | [] => ([], scope)
  | .bind name type value :: steps =>
    let (found, out) := stepsUnwrappings file (scope.bind name.text type.text) steps
    (Value.unwrappings file scope value type.text ++ found, out)
  | .call _ _ arguments :: steps =>
    let (found, out) := stepsUnwrappings file scope steps
    (Value.argUnwrappings file scope arguments [] ++ found, out)
  | .ask name type _ _ arguments :: steps =>
    let (found, out) :=
      stepsUnwrappings file (if name.text == "_" then scope else scope.bind name.text type.text) steps
    (Value.argUnwrappings file scope arguments [] ++ found, out)
termination_by steps => (sizeOf steps, 0)
end

/-- What a function's steps and its returned value do with unwrapped types. -/
def FnDecl.unwrappings (file : File) (f : FnDecl) : List Unwrapping :=
  let (found, out) := stepsUnwrappings file { values := f.scope } f.steps
  found ++ Value.unwrappings file out f.returnValue f.result.text

/-- Whether a type can be unwrapped: it is declared and stored as `int` or `long`. -/
def File.unwrappable (file : File) (type : String) : Bool :=
  let primitive := file.storedPrimitive type
  primitive == "int" || primitive == "long"

/-- W1: each type `unwraps` names is declared, stored as `int` or `long`, and named
once. -/
def unwrapsListErrors (file : File) (f : FnDecl) : List Error :=
  let rec go : List String → List Name → List Error
    | _, [] => []
    | seen, type :: rest =>
      (if file.unwrappable type.text then [] else [{
        id := .W1
        message := s!"`{type.text}` is not a declared type stored as `int` or `long`, so it cannot be unwrapped"
        position := type.position
        found := .text type.text
        fix := "a type stored as `int` or `long`, such as `type Minute: int in 0..<60`" }]) ++
      (if seen.contains type.text then [{
        id := .W1
        message := s!"`{type.text}` is already in `unwraps`"
        position := type.position
        found := .text type.text
        fix := s!"name `{type.text}` once" }] else []) ++
      go (type.text :: seen) rest
  go [] f.unwraps

/-- W2, W3 and U15 for one function: every conversion and every value read inside one
has a type the function unwraps, and every type it unwraps is used. -/
def unwrappingErrors (file : File) (f : FnDecl) : List Error :=
  let listed := f.unwraps.map (·.text)
  let found := f.unwrappings file
  let used := found.map fun
    | .converts type => type.text
    | .reads type _ => type
  (found.flatMap fun
    | .converts type =>
      if listed.contains type.text then [] else [{
        id := .W2
        message := s!"`{f.name.text}` converts to `{type.text}`, but does not unwrap it"
        position := type.position
        found := .text type.text
        fix := s!"add `{type.text}` to `unwraps`" }]
    | .reads type at_ =>
      if listed.contains type then [] else [{
        id := .W3
        message := s!"`{at_.text}` has type `{type}`, which `{f.name.text}` does not unwrap"
        position := at_.position
        found := .text at_.text
        fix := s!"add `{type}` to `unwraps`" }]) ++
  ((f.unwraps.filter fun type => file.unwrappable type.text && !used.contains type.text).map fun type => {
    id := .U15
    message := s!"`{f.name.text}` unwraps `{type.text}` but never converts to it or reads it inside a conversion"
    position := type.position
    found := .text type.text
    fix := s!"remove `{type.text}` from `unwraps`" })

/-- The errors of every function's `unwraps` and conversions. -/
def conversionCheckErrors (file : File) : List Error :=
  file.fns.flatMap fun f => unwrapsListErrors file f ++ unwrappingErrors file f

end Buttermilk
