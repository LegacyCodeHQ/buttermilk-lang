import Buttermilk.Valid
import Buttermilk.Claims
import Buttermilk.MatchPart
import Buttermilk.Copy
import Buttermilk.PredicateClosure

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

/-- One successful lookup, with the saved key the evaluator used. -/
private structure MapEntryEvidence where
  receiver : String
  key : MapKey
  savedKey : Name

/-- What is known where a value is written. -/
private structure Around where
  /-- The names in scope, each with its type. -/
  scope : ValueScope
  /-- The parts an enclosing arm matched, as written, each with the value bound to them. -/
  matched : List (List String × Name) := []
  /-- Whether a function runs the value, so that it can bind one before it. -/
  runs : Bool := false
  receiver : Option ParamDecl := none
  listLengths : List (String × Nat) := []
  mapEntries : List MapEntryEvidence := []

/-- A new binding hides what was matched through an earlier one. -/
private def Around.bind (env : Around) (name type : String) : Around :=
  { env with
    scope := env.scope.bind name type
    matched := env.matched.filter (·.1.head? != some name)
    listLengths := env.listLengths.filter (·.1 != name)
    mapEntries := env.mapEntries.filter (fun entry => entry.receiver != name && !entry.key.usesRoot name) }

/-- Read the key already evaluated by a successful lookup of this receiver and key. -/
private def Around.savedMapKey? (env : Around) (receiver : Name) (requested : Value) : Option Name := do
  let key ← MapKey.identify requested
  let entry ← env.mapEntries.find? (fun entry => entry.receiver == receiver.text && entry.key == key)
  return entry.savedKey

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
  closures : Option PredicateClosures := none
  cases : List PredicateCase := []
  removals : List (String × Name) := []
  lookups : List (Name × Name) := []
  generatedTypes : List (String × String) := []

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
  modify fun s => { s with
    taken := name.text :: s.taken
    prelude := s.prelude.append ⟨[.bind name ⟨type, head.position⟩ (.path subject rest)], false⟩ }
  return (name, [], { env with
    scope := env.scope.bind name.text type
    matched := (head.text :: parts.map (·.text), name) :: env.matched })

private def freshLocal (base : Name) : Resolving Name := do
  let name := matchedName (← get).taken base []
  modify fun s => { s with taken := name.text :: s.taken }
  return name

/-- Keep the other map entries and optionally put a new entry at the matched key. -/
private def changeMapEntry (receiver : ParamDecl) (keyType savedKey operation : Name)
    (replacement : Option Name) : Resolving Value := do
  let position := operation.position
  let row ← freshLocal ⟨"mapEntry", position⟩
  let kept ← freshLocal ⟨"mapRemainder", position⟩
  let append := fun item => Value.listAppend (.path kept []) (.path item []) operation receiver.type.text
  let onMatch := (replacement.map append).getD (.path kept [])
  let selected := Value.ifValue ⟨.equal, position, false⟩
    (.path row [mapKeyPart]) (.path savedKey []) keyType.text ⟨none, onMatch⟩ ⟨none, append row⟩ position
  return .forValue row (.path receiver.name []) receiver.type.text kept (.list [] position) ⟨none, selected⟩ position

/-- Give an expression a fresh local name at its own evaluation point. -/
private def saveAt (base : Name) (value : Value) (type : String) : Resolving Name := do
  let name := matchedName (← get).taken base []
  modify fun s => { s with
    taken := name.text :: s.taken
    generatedTypes := (name.text, type) :: s.generatedTypes
    prelude := s.prelude.append ⟨[.bind name ⟨type, ⟨0, 0⟩⟩ value], true⟩ }
  return name

/-- A fresh value's type is available before its binding joins the surrounding block. -/
private def resolvedType? (file : File) (env : Around) (value : Value) : Resolving (Option String) := do
  let found := env.scope.typeOf? file value
  match value with
  | .path name [] =>
    let generated := (← get).generatedTypes
    return found.orElse fun _ => generated.lookup name.text
  | _ => return found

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
    f.result.text == receiver.type.text && !file.isSetType receiver.type.text && !file.isMapType receiver.type.text && file.listItem? receiver.type.text == some item.type.text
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

private def removalStateType (list : Name) : Resolving Name := do
  if let some name := (← get).removals.lookup list.text then return name
  let name ← freshLocal ⟨"ListRemovalState", ⟨0, 0⟩⟩
  modify fun s => { s with removals := (list.text, name) :: s.removals }
  return name

private def removal (fn item : Name) (shape : RemovalShape) (target condition : Value)
    (steps : List Step) (collectionType : String := shape.listType) : Resolving Value := do
  let state ← freshLocal ⟨"removalState", fn.position⟩
  let skipped ← freshLocal ⟨"removedItem", fn.position⟩
  let skipState ← freshLocal ⟨"alreadyRemoved", fn.position⟩
  return removalFold fn item state skipped skipState shape target condition steps collectionType

/-- Membership is tested internally, so the result depends only on the key. -/
private def insertionPresence (receiver receiverType key keyType : Name) (keyPath : List Name)
    (position : Position) : Resolving Value := do
  let item ← freshLocal ⟨"collectionItem", position⟩
  let found ← freshLocal ⟨"collectionItemFound", position⟩
  let test := Value.ifValue ⟨.equal, position, false⟩ (.path item keyPath) (.path key []) keyType.text
    ⟨none, .number "1" position⟩ ⟨none, .path found []⟩ position
  return .forValue item (.path receiver []) receiverType.text found (.number "0" position) ⟨none, test⟩ position

private def PredicateClosures.alias? (plan : PredicateClosures) (type : String) : Option PredicateAlias :=
  plan.aliases.find? (·.name.text == type)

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
  | .call ⟨"#typed count", position⟩ [.path result [], argument] => do
    if !importsCount file.imports then
      return invalidCount position "import `count` from `std.lists` to use a typed count"
    if !env.runs then return invalidCount position "a typed count belongs in a function body"
    let some (declaration@{ body := .stored storage, .. }) := file.typeNamed? result.text
      | return invalidCount position s!"`{result.text}` must be a declared integer type"
    if storage.text != "int" && storage.text != "long" then
      return invalidCount position s!"`{result.text}` must be stored as `int` or `long`"
    let argument ← argument.resolve file env ""
    let some listType ← resolvedType? file env argument
      | return invalidCount position "the count argument must have a named list type"
    let some (list@{ body := .list .., .. }) := file.typeNamed? listType
      | return invalidCount position s!"`{listType}` is not a list type"
    if list.isSet || list.mapItems.isSome then return invalidCount position "list count requires a list"
    let exactLength := argument.knownListLength (fun name => env.listLengths.lookup name)
    match exactLength with
    | some length =>
      if !declaration.admits length || integerMax storage.text < (length : Int) then
        return invalidCount position s!"a count of {length} does not fit `{result.text}`"
    | none =>
      let some (lower, upper) := list.lengthBounds?
        | return invalidCount position s!"cannot establish the length of the list counted as `{result.text}`"
      if !declaration.countFits lower upper then
        return invalidCount position s!"list lengths in {lower}..<{upper} do not fit `{result.text}`"
    let part := Name.mk (countPartPrefix ++ result.text) position
    -- A pure path can be read in place. Keeping it visible lets a subsequent
    -- comparison refine that exact list rather than an unrelated value.
    if let .path head parts := argument then
      if (file.countPartResult? list part.text).isSome then
        return .path head (parts ++ [part])
    let counted ← saveAt ⟨"countedList", ⟨0, 0⟩⟩ argument listType
    let value := match exactLength with
      | some length => Value.number (toString length) position
      | none => .path counted [part]
    let bound ← saveAt ⟨"listCount", position⟩ value result.text
    return .path bound []
  | .call ⟨"#predicate", at_⟩ [.path parameter [], .path item [], condition] => do
    let unchanged := Value.call ⟨predicateLambdaName, at_⟩ [.path parameter [], .path item [], condition]
    let some plan := (← get).closures | return unchanged
    let some alias := plan.alias? type | return unchanged
    if !env.runs || alias.item.text != item.text then return unchanged
    let inside := env.bind parameter.text item.text
    let (own, condition) ← apart (condition.resolve file inside joinedType)
    let uses := stepUses file joinedType condition inside.scope.values own.steps
    let captures := env.scope.values.filterMap fun (name, type) =>
      if name != parameter.text && uses.contains (.inScope name) then
        some (PartDecl.mk ⟨name, at_⟩ ⟨type, at_⟩)
      else none
    let refinements := captures.filterMap fun part => do
      let choice ← env.scope.choices.lookup part.name.text
      let { body := .choices choices, .. } ← file.typeNamed? part.type.text | none
      return CaptureRefinement.mk part.name choice.tag choices
    let tag ← freshLocal ⟨"predicateSite", ⟨0, 0⟩⟩
    modify fun s => { s with
      cases := ⟨alias.name.text, tag, captures, refinements, parameter, own.steps, condition⟩ :: s.cases }
    return .tag { tag with position := at_ } (captures.map fun part => (part.name, .path part.name []))
  | .call fn [target, item] => do
    if fn.text == removeMapItemName && importsMapRemoval file.imports then
      let blocked := Value.call { fn with text := mapRemovalMarker } []
      let some parameter := env.receiver | return blocked
      let .path receiver [] := target | return blocked
      if receiver.text != parameter.name.text then return blocked
      let some { mapItems := some (keyType, _), .. } := file.typeNamed? parameter.type.text
        | return blocked
      let some savedKey := env.savedMapKey? receiver item | return blocked
      return ← changeMapEntry parameter keyType savedKey fn none
    if fn.text == appendName && importsAppend file.imports then
      let target ← target.resolve file env type
      let receiver := (← resolvedType? file env target).getD type
      if file.isSetType receiver || file.isMapType receiver then
        return .call { fn with text := "#appendItem requires a list" } []
      let itemType := (file.listItem? receiver).getD ""
      let (later, item) ← apart (item.resolve file env itemType)
      return .listAppend (← before target receiver later) item fn receiver
    if importsRemoval file.imports fn.text ||
        (fn.text == addItemName && (importsSetInsertion file.imports || importsMapAddition file.imports)) ||
        (fn.text == getMapItemName && importsMapLookup file.imports) ||
        (fn.text == replaceMapItemName && importsMapReplacement file.imports) then
      return .call (blockedRemovalName fn) []
    return .call fn (← Value.resolveArgs file env [target, item] (file.paramTypes fn.text))
  | .call fn@⟨"replaceItem", _⟩ [.path receiver [], requested, value] => do
    if !importsMapReplacement file.imports then
      return .call fn (← Value.resolveArgs file env [.path receiver [], requested, value] (file.paramTypes fn.text))
    let blocked := Value.call (blockedRemovalName fn) []
    let some parameter := env.receiver | return blocked
    if receiver.text != parameter.name.text then return blocked
    let some { body := .list entry _, mapItems := some (keyType, valueType), .. } := file.typeNamed? parameter.type.text
      | return blocked
    let some savedKey := env.savedMapKey? receiver requested | return blocked
    let value ← value.resolve file env valueType.text
    let candidate := Value.parts [(mapKeyPart, .path savedKey []), (mapValuePart, value)] fn.position
    let candidate ← saveAt ⟨"mapReplacementEntry", ⟨0, 0⟩⟩ candidate entry.text
    return ← changeMapEntry parameter keyType savedKey fn (some candidate)
  | .call fn arguments => do
    if fn.text == removeMapItemName && importsMapRemoval file.imports then
      return .call { fn with text := mapRemovalMarker } []
    if importsRemoval file.imports fn.text ||
        (fn.text == addItemName && (importsSetInsertion file.imports || importsMapAddition file.imports)) ||
        (fn.text == getMapItemName && importsMapLookup file.imports) ||
        (fn.text == replaceMapItemName && importsMapReplacement file.imports) then
      return .call (blockedRemovalName fn) []
    return .call fn (← Value.resolveArgs file env arguments (file.paramTypes fn.text))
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
    let receiver := (← resolvedType? file env target).getD ""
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
  | .ifValue _ (.call fn [.path receiver [], requested]) (.path stored []) "#map lookup" matched missing position => do
    let blocked := Value.call (blockedRemovalName fn) []
    let some parameter := env.receiver | return blocked
    if fn.text != getMapItemName || !importsMapLookup file.imports || receiver.text != parameter.name.text then
      return blocked
    let some { mapItems := some (keyType, valueType), .. } := file.typeNamed? parameter.type.text
      | return blocked
    let identity := MapKey.identify requested
    let requested ← requested.resolve file env keyType.text
    let key ← saveAt ⟨"mapLookupKey", ⟨0, 0⟩⟩ requested keyType.text
    let row ← freshLocal ⟨"mapEntry", position⟩
    let previous ← freshLocal ⟨"mapLookupPrevious", position⟩
    let state ← freshLocal ⟨"MapLookupState", ⟨0, 0⟩⟩
    modify fun s => { s with lookups := (state, valueType) :: s.lookups }
    let pick := Value.ifValue ⟨.equal, position, false⟩ (.path row [mapKeyPart]) (.path key []) keyType.text
      ⟨none, .tag mapLookupFound [(mapValuePart, .path row [mapValuePart])]⟩
      ⟨none, .path previous []⟩ position
    let scanned := Value.forValue row (.path receiver []) parameter.type.text previous
      (.path mapLookupMissing []) ⟨none, pick⟩ position
    let result ← saveAt ⟨"mapLookupResult", position⟩ scanned state.text
    let matchedEnv := match identity with
      | some identity => { env with mapEntries := ⟨receiver.text, identity, key⟩ :: env.mapEntries }
      | none => env
    let (matchedPrelude, matched) ← apart (resolveBranch file (matchedEnv.bind stored.text valueType.text) type matched)
    let matched := matched.after
      (.bind stored valueType (.path result [mapValuePart]) :: matchedPrelude.steps)
    let (missingPrelude, missing) ← apart (resolveBranch file env type missing)
    let missing := missing.after missingPrelude.steps
    return .matchValue result [] [
      { tag := mapLookupFound, steps := matched.steps, result := matched.result },
      { tag := mapLookupMissing, steps := missing.steps, result := missing.result }] position
  | .ifValue _ (.call fn _) _ "#map lookup" _ _ _ => return .call (blockedRemovalName fn) []
  | .ifValue _ (.call fn [.path receiver [], requested, value]) (.path updated []) "#collection insertion" inserted present position => do
    let blocked := Value.call (blockedRemovalName fn) []
    let some parameter := env.receiver | return blocked
    if fn.text != addItemName || !importsMapAddition file.imports || receiver.text != parameter.name.text then
      return blocked
    let some { body := .list entry _, mapItems := some (keyType, valueType), .. } := file.typeNamed? parameter.type.text
      | return blocked
    let requested ← requested.resolve file env keyType.text
    let key ← saveAt ⟨"mapAdditionKey", ⟨0, 0⟩⟩ requested keyType.text
    let value ← value.resolve file env valueType.text
    let candidate := Value.parts [(mapKeyPart, .path key []), (mapValuePart, value)] position
    let candidate ← saveAt ⟨"mapAdditionEntry", ⟨0, 0⟩⟩ candidate entry.text
    let seen ← insertionPresence receiver parameter.type key keyType [mapKeyPart] position
    let (presentPrelude, present) ← apart (resolveBranch file env type present)
    let (insertedPrelude, inserted) ← apart (resolveBranch file (env.bind updated.text parameter.type.text) type inserted)
    let added := Value.listAppend (.path receiver []) (.path candidate []) fn parameter.type.text
    let inserted := inserted.after (.bind updated parameter.type added :: insertedPrelude.steps)
    return .ifValue ⟨.greater, position, false⟩ seen (.number "0" position)
      joinedType (present.after presentPrelude.steps) inserted position
  | .ifValue _ (.call fn [.path receiver [], requested]) (.path updated []) "#collection insertion" inserted present position => do
    let blocked := Value.call (blockedRemovalName fn) []
    let some parameter := env.receiver | return blocked
    if fn.text != addItemName || !importsSetInsertion file.imports || receiver.text != parameter.name.text then
      return blocked
    let some { body := .list item _, limits := none, isSet := true, .. } := file.typeNamed? parameter.type.text
      | return blocked
    let requested ← requested.resolve file env item.text
    let key ← saveAt ⟨"setInsertionKey", ⟨0, 0⟩⟩ requested item.text
    let seen ← insertionPresence receiver parameter.type key item [] position
    let collection := Value.path receiver []
    let (presentPrelude, present) ← apart (resolveBranch file env type present)
    let (insertedPrelude, inserted) ← apart (resolveBranch file (env.bind updated.text parameter.type.text) type inserted)
    let added := Value.listAppend collection (.path key []) fn parameter.type.text
    let inserted := inserted.after (.bind updated parameter.type added :: insertedPrelude.steps)
    return .ifValue ⟨.greater, position, false⟩ seen (.number "0" position)
      joinedType (present.after presentPrelude.steps) inserted position
  | .ifValue _ (.call fn _) _ "#collection insertion" _ _ _ => return .call (blockedRemovalName fn) []
  | .ifValue _ (.call fn [.path destination [], .path receiver [], requested]) (.path remaining []) "#list removal" yes no position => do
    let blocked := Value.call (blockedRemovalName fn) []
    let some parameter := env.receiver | return blocked
    if fn.text != removeSetItemName || !importsSetRemoval file.imports || receiver.text != parameter.name.text then
      return blocked
    let some { body := .list item true, isSet := true, .. } := file.typeNamed? parameter.type.text | return blocked
    let some { body := .list outItem false, limits := none, isSet := true, .. } := file.typeNamed? destination.text | return blocked
    if item.text != outItem.text then return blocked
    let requested ← requested.resolve file env item.text
    let key ← saveAt ⟨"setRemovalKey", ⟨0, 0⟩⟩ requested item.text
    let member ← freshLocal ⟨"setMember", position⟩
    let condition := Value.ifValue ⟨.equal, position, false⟩ (.path member []) (.path key []) item.text
      ⟨none, .number "1" position⟩ ⟨none, .number "0" position⟩ position
    let shape := removalShape destination
    let stateType ← removalStateType destination
    let partition ← removal fn member shape (.path receiver []) condition [] parameter.type.text
    let result ← saveAt ⟨"setRemoval", position⟩ partition stateType.text
    let skipped ← freshLocal ⟨"removedMember", position⟩
    let accumulator ← freshLocal ⟨"foundMember", position⟩
    let (selectedPrelude, selected) ← apart (resolveBranch file (env.bind remaining.text shape.listType) type yes)
    let selected := selected.after
      (.bind remaining destination (.path result [shape.remaining]) :: selectedPrelude.steps)
    let (missedPrelude, missed) ← apart (resolveBranch file env type no)
    return .ifValue ⟨.greater, position, false⟩ (removedAny shape result skipped accumulator position)
      (.number "0" position) joinedType selected (missed.after missedPrelude.steps) position
  | .ifValue _ (.call fn [.path receiver [], predicate]) (.path remaining []) "#list removal" yes no position => do
    let blocked := Value.call (blockedRemovalName fn) []
    let some parameter := env.receiver | return blocked
    if parameter.name.text != receiver.text || !importsRemoval file.imports fn.text then return blocked
    let some { body := .list expected false, isSet := false, mapItems := none, .. } := file.typeNamed? parameter.type.text
      | return blocked
    let shape := removalShape parameter.type
    let resolvePredicate : Resolving (Option (Name × Value × List Step)) := match predicate with
      | .call ⟨"#predicate", _⟩ [.path item [], .path itemType [], condition] => do
        if itemType.text != expected.text then return none
        let (own, condition) ← apart (condition.resolve file (env.bind item.text expected.text) joinedType)
        return some (item, condition, own.steps)
      | argument => do
        let some plan := (← get).closures | return none
        let argument ← argument.resolve file env ""
        let candidate := (env.scope.typeOf? file argument).getD ""
        let some alias := plan.alias? candidate | return none
        if alias.item.text != expected.text then return none
        let argument ← saveCompound "removalPredicate" candidate argument
        let element ← freshLocal ⟨"removalItem", position⟩
        let condition := alias.test plan.result argument (.path element [])
          ⟨none, .number "1" position⟩ ⟨none, .number "0" position⟩ position
        return some (element, condition, [])
    let some (element, condition, steps) := ← resolvePredicate | return blocked
    let stateType ← removalStateType parameter.type
    let partition ← removal fn element shape (.path receiver []) condition steps
    let result ← saveAt ⟨"listRemoval", position⟩ partition stateType.text
    let skipped ← freshLocal ⟨"removedCopy", position⟩
    let accumulator ← freshLocal ⟨"foundCopy", position⟩
    let (selectedPrelude, selected) ← apart (resolveBranch file (env.bind remaining.text shape.listType) type yes)
    let selected := selected.after
      (.bind remaining parameter.type (.path result [shape.remaining]) :: selectedPrelude.steps)
    let (missedPrelude, missed) ← apart (resolveBranch file env type no)
    return .ifValue ⟨.greater, position, false⟩ (removedAny shape result skipped accumulator position)
      (.number "0" position) joinedType selected (missed.after missedPrelude.steps) position
  | .ifValue _ (.call fn _) _ "#list removal" _ _ _ => return .call (blockedRemovalName fn) []
  | .ifValue op (.call ⟨"#predicateTest", at_⟩ [.call fn [argument]]) right given yes no position => do
    let some plan := (← get).closures
      | return .ifValue op (.call ⟨"#predicateTest", at_⟩ [.call fn [argument]]) right given yes no position
    let (name, parts) := env.path fn []
    let typeOfPredicate := (env.scope.follow file name parts).getD ""
    let some alias := plan.alias? typeOfPredicate
      | return .ifValue op (.call ⟨"#predicateTest", at_⟩ [.call fn [argument]]) right given yes no position
    let argument ← argument.resolve file env alias.item.text
    let yes ← resolveBranch file env type yes
    let no ← resolveBranch file env type no
    return alias.test plan.result (.path name parts) argument yes no position
  | .ifValue op left right given yes no position => do
    -- A joined condition's value is a number the reader wrote, not one of a type in scope.
    if given == joinedType then
      return .ifValue op (← left.resolve file env joinedType) right joinedType
        (← resolveBranch file env type yes) (← resolveBranch file env type no) position
    let left ← left.resolve file env ""
    let (later, right) ← apart (right.resolve file env "")
    let leftType ← resolvedType? file env left
    let rightType ← resolvedType? file env right
    let operandType := (leftType.orElse fun _ => rightType).getD ""
    let left ← before left operandType later
    return .ifValue op left right operandType (← resolveBranch file env type yes)
      (← resolveBranch file env type no) position
  | .forValue item collection _ accumulator initial ⟨steps, result⟩ position => do
    let collection ← collection.resolve file env ""
    let collectionType := (env.scope.typeOf? file collection).getD ""
    if file.isSetType collectionType || file.isMapType collectionType then
      return .call ⟨"#ordered for requires a list or range", position⟩ []
    let itemType := (file.iterationItem? collectionType).getD ""
    let bodyEnv := (env.bind item.text itemType).bind accumulator.text type
    let (later, initial) ← apart (initial.resolve file env type)
    let collection ← before collection collectionType later
    let (own, body) ← apart (resolveBranch file bodyEnv type ⟨steps, result⟩)
    return .forValue item collection collectionType accumulator initial (body.after own.steps) position
  | .convert target value => do
    if (file.listItem? target.text).isSome then
      return .convert target (← value.resolve file env target.text)
    return .convert target value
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
    let bound := env.bind name.text type.text
    let bound := match value.knownListLength (fun name => env.listLengths.lookup name) with
      | some length => { bound with listLengths := (name.text, length) :: bound.listLengths }
      | none => bound
    let (rest, out) ← resolveSteps file bound steps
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
  ((value.resolve file { scope := { values := env } } type).run { taken := [] }).1

private def Value.resolveArgsAlone (file : File) (env : List (String × String)) (values : List Value)
    (types : List String) : List Value :=
  ((Value.resolveArgs file { scope := { values := env } } values types).run { taken := [] }).1

/-- A function's steps and result resolved. -/
private def FnDecl.resolveBody (file : File) (f : FnDecl) : Resolving (List Step × Value) := do
  let receiver := if f.method then f.params.head? else none
  let (steps, env) ← resolveSteps file { scope := { values := f.scope }, runs := true, receiver } f.steps
  let (own, result) ← apart (f.returnValue.resolve file env f.result.text)
  return (steps ++ own.steps, result)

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
private def Decl.resolveTracked (file : File) : Decl → Resolving Decl
  | .value v => pure (.value { v with value := v.value.resolveAlone file [] v.type.text })
  | .op d =>
    match d.form with
    | .defined sym left right body =>
      let env := [(left.text, d.type.text), (right.text, d.type.text)]
      pure (.op { d with form := .defined sym left right (body.resolveAlone file env d.type.text) })
    | .short _ => pure (.op d)
  | .fn f => do
    let (steps, returnValue) ← f.resolveBody file
    let (post, claims) := promoteGuarantees file f
    return .fn { f with steps, returnValue, post, claims }
  | .test t => pure (.test { t with lines := resolveTestLines file [] t.lines })
  | d => pure d

def Decl.resolve (file : File) (decl : Decl) : Decl :=
  ((decl.resolveTracked file).run { taken := file.takenNames }).1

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
  let prepared := (prepareMaps file declarations).map fun d => (file.markAppend d.2 d.1, d.2)
  let scope := { file with decls := prepared.map Prod.fst }
  let plan := scope.predicateClosures
  let resolving := prepared.mapM fun (decl, imports) => decl.resolveTracked { scope with imports := imports }
  let (decls, state) := resolving.run { taken := plan.taken, closures := some plan }
  let decls := decls.filter fun
    | .type t => t.body.predicateItem?.isNone
    | _ => true
  let removals := state.removals.reverse.map fun (list, name) =>
    (removalShape ⟨list, name.position⟩).declaration name
  let resolved := { file with decls := decls ++ removals ++ state.lookups.reverse.map (fun (name, value) => mapLookupState name value) ++ plan.declarations state.cases.reverse }
  promoteOrderingPosts resolved resolved.fns.length

/-- A file with each call of a type's function resolved. -/
def File.resolve (file : File) : File :=
  file.resolveDeclarations (file.decls.map (·, file.imports))

end Buttermilk
