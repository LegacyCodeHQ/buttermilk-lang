import Buttermilk.Valid
import Buttermilk.Claims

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
  | .ifValue op left right given yes no position =>
    -- A joined condition's value is a number the reader wrote, not one of a type in scope.
    if given == joinedType then
      .ifValue op (left.resolve file env joinedType) right joinedType
        (resolveBranch file env type yes) (resolveBranch file env type no) position
    else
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

/-- A clause form as a claim: `result + 1 == stock` compares `result + 1` with
`stock`. -/
def Predicate.asClaim (c : Predicate) : Claim :=
  { holds := .compare
      (c.offsets.foldl (fun acc o =>
        .binary { op := if o.subtract then .minus else .plus, position := o.amount.position } acc (.number o.amount.text o.amount.position))
        (.path c.subject []))
      c.comparison
      (match c.parameter with
        | some n => .path n []
        | none => .number c.literal c.position)
    keyword := c.subject.position
    form := some c }

/-- Whether the clause forms can prove a function's guarantees: a pure function with
an integer result and, when it takes one parameter, an integer parameter. A function
that unwraps types has its guarantees proved by every input, since bounds do not
follow a conversion (notebook: reference/conversions). -/
def clauseFormsApply (file : File) (f : FnDecl) : Bool :=
  !f.entry && f.unwraps.isEmpty && intBacked file f.result.text &&
    match f.params with
    | [p] => intBacked file p.type.text
    | _ => true

/-- A guarantee in a clause form the clause forms cannot prove, on a function whose
signature they do not take, is a claim. -/
def promoteGuarantees (file : File) (f : FnDecl) : List Predicate × List Claim :=
  let plain := fun (c : Predicate) => c.fields.isNone && c.sumField.isNone && c.addend.isNone && c.field.isNone
  -- A requirement on a field keeps the guarantees for the field-range check
  -- (notebook: reference/verification, "A field's range").
  if f.entry || (f.relations.isEmpty && clauseFormsApply file f) || f.pre.any (·.field.isSome) || !f.post.all plain then (f.post, f.claims)
  else ([], f.post.map Predicate.asClaim ++ f.claims)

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
    let (post, claims) := promoteGuarantees file f
    .fn { f with steps, returnValue := f.returnValue.resolve file env f.result.text, post, claims }
  | .test t => .test { t with lines := resolveTestLines file [] t.lines }
  | d => d

/-- Keep ordinary range evidence when it exists. Move an otherwise unproved
comparison to the expression checker only when the ordering proof succeeds. -/
private def promoteOrderingPost (file : File) (f : FnDecl) (c : Predicate) : Bool :=
  !f.entry && c.parameter.isSome && c.offsets.isEmpty && c.field.isNone && c.fieldTail.isEmpty &&
    c.fields.isNone && c.sumField.isNone && c.addend.isNone &&
    (match (Verification.checkGuarantee file f c).error? with
     | some { id := .K5, .. } => Verification.returnRelationProved file f c.asClaim
     | _ => false)

private def promoteOrderingPosts (file : File) : Nat → File
  | 0 => file
  | remaining + 1 =>
    let decls := file.decls.map fun
      | .fn f =>
        let (claims, post) := f.post.partition (promoteOrderingPost file f)
        (Decl.fn { f with post, claims := claims.map Predicate.asClaim ++ f.claims }, !claims.isEmpty)
      | d => (d, false)
    if decls.any (·.2) then promoteOrderingPosts { file with decls := decls.map (·.1) } remaining
    else file

/-- A file with each call of a type's function resolved. -/
def File.resolve (file : File) : File :=
  let resolved := { file with decls := file.decls.map (Decl.resolve file) }
  promoteOrderingPosts resolved resolved.fns.length

end Buttermilk
