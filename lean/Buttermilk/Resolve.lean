import Buttermilk.Valid

/-!
# Resolving calls of a type's functions

`price.doubled()` names a function of `price`'s type, which only the names in scope
tell. The reader leaves that type empty; `File.resolve` fills it in, each value with
the names in scope where it is written, as the checker sees them. `Fits` checks
that what is filled in is the value's type, so a call resolved wrongly, or not at
all, is refused (F12) (notebook: reference/functions#a-type-s-functions).
-/

namespace Buttermilk

private def fieldTypes (file : File) (type : String) : List (String × String) :=
  match file.typeNamed? type with
  | some { body := .parts parts, .. } => parts.map fun part => (part.name.text, part.type.text)
  | _ => []

private def choiceFieldTypes (file : File) (type tag : String) : List (String × String) :=
  ((choiceOf? file type tag).map (·.parts)).getD [] |>.map fun part => (part.name.text, part.type.text)

mutual
/-- A value with each call of a type's function given the type of the value it is
called on, with `env` the names in scope, each with its type. -/
private def Value.resolve (file : File) (env : ValueScope) (type : String) : Value → Value
  | .parts fields position => .parts (Value.resolveFields file env fields (fieldTypes file type)) position
  | .tag name fields => .tag name (Value.resolveFields file env fields (choiceFieldTypes file type name.text))
  | .binary op left right => .binary op (left.resolve file env type) (right.resolve file env type)
  | .call fn arguments => .call fn (Value.resolveArgs file env arguments (file.paramTypes fn.text))
  | .range left right position =>
    let item := (file.rangeItem? type).getD ""
    .range (left.resolve file env item) (right.resolve file env item) position
  | .list items position =>
    .list (Value.resolveArgs file env items (List.replicate items.length ((file.listItem? type).getD ""))) position
  | .method target fn arguments _ =>
    let target := target.resolve file env ""
    let receiver := (env.typeOf? file target).getD ""
    let key := methodKey receiver fn.text
    let listItem := file.listItem? receiver
    let appends := fn.text == "append" && listItem.isSome && (file.fnNamed? key).isNone
    let params := if appends then listItem.toList else (file.paramTypes key).drop 1
    let arguments := Value.resolveArgs file env arguments params
    match arguments with
    | [item] => if appends then .listAppend target item fn receiver else .method target fn arguments receiver
    | _ => .method target fn arguments receiver
  | .matchValue subject arms position =>
    .matchValue subject (Value.resolveArms file env subject type arms) position
  | .ifValue op left right _ yes no position =>
    let left := left.resolve file env ""
    let right := right.resolve file env ""
    let operandType := ((env.typeOf? file left).orElse fun _ => env.typeOf? file right).getD ""
    .ifValue op left right operandType (resolveBranch file env type yes) (resolveBranch file env type no) position
  | .forValue item collection _ accumulator initial body position =>
    let collection := collection.resolve file env ""
    let collectionType := (env.typeOf? file collection).getD ""
    let itemType := (file.iterationItem? collectionType).getD ""
    let bodyEnv := (env.bind item.text itemType).bind accumulator.text type
    .forValue item collection collectionType accumulator (initial.resolve file env type)
      (resolveBranch file bodyEnv type body) position
  | v => v

private def resolveBranch (file : File) (env : ValueScope) (type : String) :
    ConditionalBranch Value → ConditionalBranch Value
  | ⟨none, result⟩ => ⟨none, result.resolve file env type⟩
  | ⟨some steps, result⟩ =>
    let (steps, localEnv) := resolveSteps file env steps
    ⟨some steps, result.resolve file localEnv type⟩

/-- An arm's local bindings end with its result. -/
private def Value.resolveArms (file : File) (env : ValueScope) (subject : Name) (type : String) :
    List (MatchArm Value) → List (MatchArm Value)
  | [] => []
  | ⟨armTag, none, result⟩ :: arms =>
    ⟨armTag, none, result.resolve file (env.select file subject armTag) type⟩ ::
      Value.resolveArms file env subject type arms
  | ⟨armTag, some steps, result⟩ :: arms =>
    let (steps, localEnv) := resolveSteps file (env.select file subject armTag) steps
    ⟨armTag, some steps, result.resolve file localEnv type⟩ :: Value.resolveArms file env subject type arms

/-- Values, each resolved using its expected positional type. -/
private def Value.resolveArgs (file : File) (env : ValueScope) : List Value → List String → List Value
  | [], _ => []
  | v :: vs, types => v.resolve file env (types.headD "") :: Value.resolveArgs file env vs types.tail

/-- Parts given, each value resolved using its expected type. -/
private def Value.resolveFields (file : File) (env : ValueScope) :
    List (Name × Value) → List (String × String) → List (Name × Value)
  | [], _ => []
  | (name, v) :: fields, types =>
    (name, v.resolve file env ((types.lookup name.text).getD "")) :: Value.resolveFields file env fields types
/-- A function's steps resolved, with the names in scope after them. -/
private def resolveSteps (file : File) : ValueScope → List Step → List Step × ValueScope
  | env, [] => ([], env)
  | env, .bind name type value :: steps =>
    let (rest, out) := resolveSteps file (env.bind name.text type.text) steps
    (.bind name type (value.resolve file env type.text) :: rest, out)
  | env, .call contract operation arguments :: steps =>
    let (rest, out) := resolveSteps file env steps
    (.call contract operation (Value.resolveArgs file env arguments []) :: rest, out)
  | env, .ask name type contract operation arguments :: steps =>
    let (rest, out) := resolveSteps file (if name.text == "_" then env else env.bind name.text type.text) steps
    (.ask name type contract operation (Value.resolveArgs file env arguments []) :: rest, out)
end

/-- A test's lines resolved, with `env` its values so far. -/
def resolveTestLines (file : File) : List (String × String) → List TestLine → List TestLine
  | _, [] => []
  | env, .bind name type value :: lines =>
    .bind name type (value.resolve file ⟨env, []⟩ type.text) :: resolveTestLines file ((name.text, type.text) :: env) lines
  | env, .run fn arguments :: lines =>
    .run fn (Value.resolveArgs file ⟨env, []⟩ arguments (file.paramTypes fn.text)) :: resolveTestLines file env lines
  | env, .answer contract operation arguments value :: lines =>
    .answer contract operation (Value.resolveArgs file ⟨env, []⟩ arguments []) (value.resolve file ⟨env, []⟩ "") ::
      resolveTestLines file env lines

/-- A declaration resolved. -/
def Decl.resolve (file : File) : Decl → Decl
  | .value v => .value { v with value := v.value.resolve file ⟨[], []⟩ v.type.text }
  | .op d =>
    match d.form with
    | .defined sym left right body =>
      let env := [(left.text, d.type.text), (right.text, d.type.text)]
      .op { d with form := .defined sym left right (body.resolve file ⟨env, []⟩ d.type.text) }
    | .short _ => .op d
  | .fn f =>
    let (steps, env) := resolveSteps file ⟨f.scope, []⟩ f.steps
    .fn { f with steps, returnValue := f.returnValue.resolve file env f.result.text }
  | .test t => .test { t with lines := resolveTestLines file [] t.lines }
  | d => d

/-- A file with each call of a type's function resolved. -/
def File.resolve (file : File) : File :=
  { file with decls := file.decls.map (Decl.resolve file) }

end Buttermilk
