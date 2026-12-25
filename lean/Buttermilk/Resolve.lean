import Buttermilk.Valid
import Buttermilk.Claims
import Buttermilk.MatchPart
import Buttermilk.Copy
import Buttermilk.PredicateLambda

/-!
# Resolving calls of a type's functions

`price.doubled()` names a function of `price`'s type, which only the names in scope
tell. The reader leaves that type empty; `File.resolve` fills it in, each value with
the names in scope where it is written, as the checker sees them. `Fits` checks
that what is filled in is the value's type, so a call resolved wrongly, or not at
all, is refused (F12) (notebook: reference/functions#a-type-s-functions).

It also writes a match on parts, `match task.state { … }`, as a match on a name. The
parts are bound to a local value at the end of the steps before the match, in the same
block, and the arms read the parts through that value. Reading parts calls nothing and
always gives a value, so the program does what it says (notebook:
reference/match#matching-on-a-part).

A match on a call uses a fresh binding too. Its arguments run at the match's
evaluation point, so earlier compound values are saved before its binding and
unselected branches keep their call bindings inside the branch.

A copy, `(m with day = 12)`, is written as the value with parts it stands for (Copy).
When the replacements are out of declaration order, a function saves compound
values in written order before assembling the record.
-/

namespace Buttermilk

private def fieldTypes (file : File) (type : String) : List (String × String) :=
  match file.typeNamed? type with
  | some { body := .parts parts, .. } => parts.map fun part => (part.name.text, part.type.text)
  | _ => []

private def choiceFieldTypes (file : File) (type tag : String) : List (String × String) :=
  ((choiceOf? file type tag).map (·.parts)).getD [] |>.map fun part => (part.name.text, part.type.text)

/-- What is known where a value is written. -/
private structure Around where
  /-- The names in scope, each with its type. -/
  scope : ValueScope
  /-- The parts an enclosing arm matched, as written, each with the value bound to them. -/
  matched : List (List String × Name) := []
  /-- Whether a function runs the value, so that it can bind one before it. -/
  runs : Bool := false

/-- A new binding hides what was matched through an earlier one. -/
private def Around.bind (env : Around) (name type : String) : Around :=
  { env with scope := env.scope.bind name type, matched := env.matched.filter (·.1.head? != some name) }

private def Around.select (env : Around) (file : File) (subject tag : Name) : Around :=
  { env with scope := env.scope.select file subject tag }

/-- A path as an arm reads it: through the value bound to the parts it starts with. -/
private def Around.path (env : Around) (head : Name) (parts : List Name) : Name × List Name :=
  let written := head.text :: parts.map (·.text)
  match env.matched.find? (·.1.isPrefixOf written) with
  | some (start, name) => (⟨name.text, head.position⟩, parts.drop (start.length - 1))
  | none => (head, parts)

/-- Generated bindings before a value. Projection readings can move early.
A computed binding must follow preceding expressions and stay in its branch. -/
private structure Prelude where
  steps : List Step := []
  ordered : Bool := false

private def Prelude.append (first later : Prelude) : Prelude :=
  ⟨first.steps ++ later.steps, first.ordered || later.ordered⟩

/-- Fresh names and the bindings to write before the step being read. -/
private structure Pending where
  taken : List String
  prelude : Prelude := {}

private abbrev Resolving := StateM Pending

/-- A loop's body with these bindings before its result. -/
private def _root_.Buttermilk.ConditionalBranch.after (body : ConditionalBranch Value) (own : List Step) :
    ConditionalBranch Value :=
  if own.isEmpty then body else { body with steps := some (own ++ body.steps.getD []) }

/-- A value or block resolved apart from the steps around it, with its own bindings. -/
private def apart (resolving : Resolving α) : Resolving (Prelude × α) := do
  let before := (← get).prelude
  modify ({ · with prelude := {} })
  let result ← resolving
  let own := (← get).prelude
  modify ({ · with prelude := before })
  return (own, result)

/-- Bind the parts a match is on, when they lead to a value with choices and a function
runs the match. The arms then read those parts through the new value. -/
private def bindMatched (file : File) (env : Around) (head : Name) (parts : List Name) :
    Resolving (Name × List Name × Around) := do
  let (subject, rest) := env.path head parts
  if rest.isEmpty || !env.runs then return (subject, rest, env)
  let some type := env.scope.follow file subject rest | return (subject, rest, env)
  let some { body := .choices _, .. } := file.typeNamed? type | return (subject, rest, env)
  let name := matchedName (← get).taken head parts
  modify fun s => { taken := name.text :: s.taken
                    prelude := s.prelude.append ⟨[.bind name ⟨type, head.position⟩ (.path subject rest)], false⟩ }
  return (name, [], { env with
    scope := env.scope.bind name.text type
    matched := (head.text :: parts.map (·.text), name) :: env.matched })

private def freshLocal (base : Name) : Resolving Name := do
  let name := matchedName (← get).taken base []
  modify fun s => { s with taken := name.text :: s.taken }
  return name

/-- Give an expression a fresh local name at its own evaluation point. -/
private def saveAt (base : Name) (value : Value) (type : String) : Resolving Name := do
  let name := matchedName (← get).taken base []
  modify fun s => { taken := name.text :: s.taken
                    prelude := s.prelude.append ⟨[.bind name ⟨type, ⟨0, 0⟩⟩ value], true⟩ }
  return name

/-- Simple readings stay in place in the final expression. Save a compound value
when its evaluation would otherwise move past another expression. -/
private def saveCompound (base : String) (type : String) (value : Value) : Resolving Value := do
  match value with
  | .path .. | .number .. | .decimal .. | .text .. => pure value
  | _ =>
    if type.isEmpty then pure value
    else do
      let name ← saveAt ⟨base, value.position⟩ value type
      pure (.path name [])

private def before (value : Value) (type : String) (later : Prelude) : Resolving Value := do
  let value ← if later.ordered then saveCompound "earlierValue" type value else pure value
  modify fun s => { s with prelude := s.prelude.append later }
  return value

/-- An exact forwarding method can have the same checked append behavior at its
call sites. Methods with steps, conversions or contracts keep ordinary calls. -/
private def File.forwardsAppend (file : File) (f : FnDecl) (receiverName next : Name) : Bool :=
  match f.params with
  | [receiver, item] =>
    f.method && f.short != appendName && !f.entry && f.needs.isEmpty && f.steps.isEmpty &&
    f.unwraps.isEmpty && f.pre.isEmpty && f.post.isEmpty && f.claims.isEmpty && f.relations.isEmpty &&
    receiverName.text == receiver.name.text && next.text == item.name.text && receiver.name.text != item.name.text &&
    f.result.text == receiver.type.text && file.listItem? receiver.type.text == some item.type.text
  | _ => false

private def File.markAppend (file : File) (imports : List Import) : Decl → Decl
  | .fn f =>
    match f.returnValue with
    | .call name [.path receiverName [], .path next []] =>
      if name.text == appendName && importsAppend imports &&
        file.forwardsAppend f receiverName next then
        .fn { f with returnValue := .listAppend (.path receiverName []) (.path next []) name f.result.text }
      else .fn f
    | _ => .fn f
  | d => d

private def File.isAppendMethod (file : File) (key : String) : Bool :=
  match file.fnNamed? key with
  | some f =>
    match f.returnValue with
    | .listAppend (.path receiverName []) (.path next []) name receiver =>
      name.text == appendName && receiver == f.result.text && file.forwardsAppend f receiverName next
    | _ => false
  | none => false

mutual
/-- A value with each call of a type's function given the type of the value it is
called on, with `env` the names in scope, each with its type. -/
private def Value.resolve (file : File) (env : Around) (type : String) : Value → Resolving Value
  | .path head parts =>
    let (head, parts) := env.path head parts
    return .path head parts
  | .parts fields position => return .parts (← Value.resolveFields file env fields (fieldTypes file type)) position
  | .tag name fields =>
    return .tag name (← Value.resolveFields file env fields (choiceFieldTypes file type name.text))
  | .binary op left right => do
    let left ← left.resolve file env type
    let (later, right) ← apart (right.resolve file env type)
    return .binary op (← before left type later) right
  | .call fn [target, .call ⟨"#predicate", at_⟩ [.path item [], .path itemType [], condition]] => do
    let unchanged := Value.call fn [target, .call ⟨predicateLambdaName, at_⟩
      [.path item [], .path itemType [], condition]]
    if !env.runs || !importsRemoval file.imports fn.text then return unchanged
    let some shape := file.removalShape? type itemType.text | return unchanged
    let target ← target.resolve file env shape.listType
    let state ← freshLocal ⟨"removalState", fn.position⟩
    let skipped ← freshLocal ⟨"removedItem", fn.position⟩
    let skipState ← freshLocal ⟨"alreadyRemoved", fn.position⟩
    let (own, condition) ← apart (condition.resolve file (env.bind item.text itemType.text) joinedType)
    return (removalFold fn item state skipped skipState shape target condition own.steps)
  | .call fn [target, item] => do
    if fn.text == appendName && importsAppend file.imports then
      let target ← target.resolve file env type
      let receiver := (env.scope.typeOf? file target).getD type
      let itemType := (file.listItem? receiver).getD ""
      let (later, item) ← apart (item.resolve file env itemType)
      return .listAppend (← before target receiver later) item fn receiver
    return .call fn (← Value.resolveArgs file env [target, item] (file.paramTypes fn.text))
  | .call fn arguments => return .call fn (← Value.resolveArgs file env arguments (file.paramTypes fn.text))
  | .range left right position => do
    let item := (file.rangeItem? type).getD ""
    let left ← left.resolve file env item
    let (later, right) ← apart (right.resolve file env item)
    return .range (← before left item later) right position
  | .list items position =>
    return .list (← Value.resolveArgs file env items (List.replicate items.length ((file.listItem? type).getD ""))) position
  | .method (.path head path) fn [.parts fields position] _ => do
    let (head, path) := env.path head path
    let receiver := (env.scope.follow file head path).getD ""
    if fn.text == copyName then
      let fields ← Value.resolveFields file env fields (fieldTypes file receiver)
      match copyError? file env.scope type head path fields, file.typeNamed? receiver with
        | none, some { body := .parts parts, .. } => do
          let fields ← if env.runs && !copyInOrder parts fields then
            fields.mapM fun (name, value) => do
              let type := ((parts.find? (·.name.text == name.text)).map (·.type.text)).getD ""
              return (name, ← saveCompound (name.text ++ "Override") type value)
          else pure fields
          return .parts (copiedParts parts head path fields) position
        | _, _ => return .method (.path head path) fn [.parts fields position] ""
    let param := ((file.paramTypes (methodKey receiver fn.text)).drop 1).headD ""
    let appends := file.isAppendMethod (methodKey receiver fn.text)
    let fields ← Value.resolveFields file env fields (fieldTypes file param)
    let argument := Value.parts fields position
    return if appends then .listAppend (.path head path) argument fn receiver
      else .method (.path head path) fn [argument] receiver
  | .method target fn arguments _ => do
    let target ← target.resolve file env ""
    let receiver := (env.scope.typeOf? file target).getD ""
    let key := methodKey receiver fn.text
    let appends := file.isAppendMethod key
    let params := (file.paramTypes key).drop 1
    let (later, arguments) ← apart (Value.resolveArgs file env arguments params)
    let target ← before target receiver later
    return match arguments with
    | [item] => if appends then .listAppend target item fn receiver else .method target fn arguments receiver
    | _ => .method target fn arguments receiver
  | .matchValue subject rest arms position => do
    let (subject, rest, armEnv) ← bindMatched file env subject rest
    return .matchValue subject rest (← Value.resolveArms file armEnv subject type arms) position
  | .matchCall fn arguments arms position => do
    let some called := file.fnNamed? fn.text | return .matchCall fn arguments arms position
    if !env.runs then return .matchCall fn arguments arms position
    let some { body := .choices _, .. } := file.typeNamed? called.result.text
      | return .matchCall fn arguments arms position
    let args ← Value.resolveArgs file env arguments (called.params.map (·.type.text))
    let subject ← saveAt ⟨fn.text ++ "Result", position⟩ (.call fn args) called.result.text
    let armEnv := env.bind subject.text called.result.text
    return .matchValue subject [] (← Value.resolveArms file armEnv subject type arms) position
  | .ifValue op left right given yes no position => do
    -- A joined condition's value is a number the reader wrote, not one of a type in scope.
    if given == joinedType then
      return .ifValue op (← left.resolve file env joinedType) right joinedType
        (← resolveBranch file env type yes) (← resolveBranch file env type no) position
    let left ← left.resolve file env ""
    let (later, right) ← apart (right.resolve file env "")
    let operandType := ((env.scope.typeOf? file left).orElse fun _ => env.scope.typeOf? file right).getD ""
    let left ← before left operandType later
    return .ifValue op left right operandType (← resolveBranch file env type yes)
      (← resolveBranch file env type no) position
  | .forValue item collection _ accumulator initial ⟨steps, result⟩ position => do
    let collection ← collection.resolve file env ""
    let collectionType := (env.scope.typeOf? file collection).getD ""
    let itemType := (file.iterationItem? collectionType).getD ""
    let bodyEnv := (env.bind item.text itemType).bind accumulator.text type
    let (later, initial) ← apart (initial.resolve file env type)
    let collection ← before collection collectionType later
    let (own, body) ← apart (resolveBranch file bodyEnv type ⟨steps, result⟩)
    return .forValue item collection collectionType accumulator initial (body.after own.steps) position
  | v => return v

/-- A branch's call bindings stay inside the branch. Readings of parts can still go
before the step that holds the `if`. -/
private def resolveBranch (file : File) (env : Around) (type : String) :
    ConditionalBranch Value → Resolving (ConditionalBranch Value)
  | ⟨none, result⟩ => do
    let (own, result) ← apart (result.resolve file env type)
    if own.ordered then return ⟨some own.steps, result⟩
    modify fun s => { s with prelude := s.prelude.append own }
    return ⟨none, result⟩
  | ⟨some steps, result⟩ => do
    let (steps, localEnv) ← resolveSteps file env steps
    let (own, result) ← apart (result.resolve file localEnv type)
    return ⟨some (steps ++ own.steps), result⟩

/-- An arm's local bindings end with its result. -/
private def Value.resolveArms (file : File) (env : Around) (subject : Name) (type : String) :
    List (MatchArm Value) → Resolving (List (MatchArm Value))
  | [] => return []
  | ⟨armTag, none, result⟩ :: arms => do
    let (own, result) ← apart (result.resolve file (env.select file subject armTag) type)
    return ⟨armTag, if own.steps.isEmpty then none else some own.steps, result⟩ ::
      (← Value.resolveArms file env subject type arms)
  | ⟨armTag, some steps, result⟩ :: arms => do
    let (steps, localEnv) ← resolveSteps file (env.select file subject armTag) steps
    let (own, result) ← apart (result.resolve file localEnv type)
    return ⟨armTag, some (steps ++ own.steps), result⟩ :: (← Value.resolveArms file env subject type arms)

/-- Values, each resolved using its expected positional type. -/
private def Value.resolveArgs (file : File) (env : Around) : List Value → List String → Resolving (List Value)
  | [], _ => return []
  | v :: vs, types => do
    let type := types.headD ""
    let value ← v.resolve file env type
    let (later, rest) ← apart (Value.resolveArgs file env vs types.tail)
    return (← before value type later) :: rest

/-- Parts given, each value resolved using its expected type. -/
private def Value.resolveFields (file : File) (env : Around) :
    List (Name × Value) → List (String × String) → Resolving (List (Name × Value))
  | [], _ => return []
  | (name, v) :: fields, types => do
    let type := (types.lookup name.text).getD ""
    let value ← v.resolve file env type
    let (later, rest) ← apart (Value.resolveFields file env fields types)
    return (name, ← before value type later) :: rest

/-- A function's steps resolved, with the names in scope after them. -/
private def resolveSteps (file : File) : Around → List Step → Resolving (List Step × Around)
  | env, [] => return ([], env)
  | env, .bind name type value :: steps => do
    let (own, value) ← apart (value.resolve file env type.text)
    let (rest, out) ← resolveSteps file (env.bind name.text type.text) steps
    return (own.steps ++ .bind name type value :: rest, out)
  | env, .call contract operation arguments :: steps => do
    let (own, arguments) ← apart (Value.resolveArgs file env arguments [])
    let (rest, out) ← resolveSteps file env steps
    return (own.steps ++ .call contract operation arguments :: rest, out)
  | env, .ask name type contract operation arguments :: steps => do
    let (own, arguments) ← apart (Value.resolveArgs file env arguments [])
    let (rest, out) ← resolveSteps file (if name.text == "_" then env else env.bind name.text type.text) steps
    return (own.steps ++ .ask name type contract operation arguments :: rest, out)
end

/-- A value no function runs, with these names in scope: it can bind nothing before it. -/
private def Value.resolveAlone (file : File) (env : List (String × String)) (type : String) (value : Value) : Value :=
  ((value.resolve file { scope := ⟨env, []⟩ } type).run { taken := [] }).1

private def Value.resolveArgsAlone (file : File) (env : List (String × String)) (values : List Value)
    (types : List String) : List Value :=
  ((Value.resolveArgs file { scope := ⟨env, []⟩ } values types).run { taken := [] }).1

/-- A function's steps and result resolved. -/
private def FnDecl.resolveBody (file : File) (f : FnDecl) : List Step × Value :=
  let resolving : Resolving (List Step × Value) := do
    let (steps, env) ← resolveSteps file { scope := ⟨f.scope, []⟩, runs := true } f.steps
    let (own, result) ← apart (f.returnValue.resolve file env f.result.text)
    return (steps ++ own.steps, result)
  (resolving.run { taken := file.takenNames }).1

/-- A test's lines resolved, with `env` its values so far. -/
def resolveTestLines (file : File) : List (String × String) → List TestLine → List TestLine
  | _, [] => []
  | env, .bind name type value :: lines =>
    .bind name type (value.resolveAlone file env type.text) :: resolveTestLines file ((name.text, type.text) :: env) lines
  | env, .run fn arguments :: lines =>
    .run fn (Value.resolveArgsAlone file env arguments (file.paramTypes fn.text)) :: resolveTestLines file env lines
  | env, .answer contract operation arguments value :: lines =>
    let op := (file.contractNamed? contract.text).bind (·.opNamed? operation.text)
    let params := (op.map fun o => o.params.map (·.type.text)).getD []
    .answer contract operation (Value.resolveArgsAlone file env arguments params)
        (value.resolveAlone file env ((op.map (·.result.text)).getD "")) ::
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
  | .value v => .value { v with value := v.value.resolveAlone file [] v.type.text }
  | .op d =>
    match d.form with
    | .defined sym left right body =>
      let env := [(left.text, d.type.text), (right.text, d.type.text)]
      .op { d with form := .defined sym left right (body.resolveAlone file env d.type.text) }
    | .short _ => .op d
  | .fn f =>
    let (steps, returnValue) := f.resolveBody file
    let (post, claims) := promoteGuarantees file f
    .fn { f with steps, returnValue, post, claims }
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

/-- Resolve declarations together, retaining the primitive imports of the file in
which each declaration was written. -/
def File.resolveDeclarations (file : File) (declarations : List (Decl × List Import)) : File :=
  let prepared := declarations.map fun d => (file.markAppend d.2 d.1, d.2)
  let scope := { file with decls := prepared.map Prod.fst }
  let decls := prepared.map fun (decl, imports) => Decl.resolve { scope with imports := imports } decl
  let resolved := { file with decls }
  promoteOrderingPosts resolved resolved.fns.length

/-- A file with each call of a type's function resolved. -/
def File.resolve (file : File) : File :=
  file.resolveDeclarations (file.decls.map (·, file.imports))

end Buttermilk
