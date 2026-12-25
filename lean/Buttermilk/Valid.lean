import Buttermilk.ListCount
import Buttermilk.PredicateLambda
import Buttermilk.Double
import Buttermilk.ListAppend
import Buttermilk.Match
import Buttermilk.Range

/-!
# Valid files

What the language accepts, stated as the rules in the notebook (reference/types,
reference/values and reference/operations), apart from how the checker computes it. `check_eq_nil_iff` in
`Buttermilk/Check.lean` proves the checker accepts exactly these files.
-/

namespace Buttermilk

-- #region valid
/-- An uppercase ASCII letter, `A` to `Z`. -/
def IsAsciiUpper (c : Char) : Prop := 'A' ≤ c ∧ c ≤ 'Z'

/-- A lowercase ASCII letter, `a` to `z`. -/
def IsAsciiLower (c : Char) : Prop := 'a' ≤ c ∧ c ≤ 'z'

/-- An ASCII letter or digit: `A` to `Z`, `a` to `z`, or `0` to `9`. -/
def IsAsciiLetterOrDigit (c : Char) : Prop :=
  ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9')

/-- T3: a type name starts with an uppercase ASCII letter, then has only ASCII
letters and digits. -/
def ValidTypeName (name : String) : Prop :=
  ∃ first rest, name.toList = first :: rest ∧
    IsAsciiUpper first ∧ ∀ c ∈ rest, IsAsciiLetterOrDigit c

/-- V1, T6 and T7: a value, part or tag name starts with a lowercase ASCII letter,
then has only ASCII letters and digits. -/
def ValidLowerName (name : String) : Prop :=
  ∃ first rest, name.toList = first :: rest ∧
    IsAsciiLower first ∧ ∀ c ∈ rest, IsAsciiLetterOrDigit c

/-- A word that names a primitive: `int` or `string`. -/
def IsPrimitive (word : String) : Prop := word = "int" ∨ word = "long" ∨ word = "double" ∨ word = "string"

/-- One part of a type: a valid name (T6), and a type that is no primitive (T2) and
is declared in the file (T10). -/
def ValidPart (file : File) (part : PartDecl) : Prop :=
  ValidLowerName part.name.text ∧ ¬ IsPrimitive part.type.text ∧
    (file.typeNamed? part.type.text).isSome

/-- The parts of a type, or of one of its choices: each valid, and no two with the
same name (T5). -/
def ValidParts (file : File) (parts : List PartDecl) : Prop :=
  (∀ part ∈ parts, ValidPart file part) ∧ (parts.map (·.name.text)).Nodup

/-- What a type is stored as: a primitive (T1); valid parts; or at least two choices
(T11), each with a valid tag (T7) and valid parts, and no two with the same tag
(T8). -/
def ValidBody (file : File) : TypeBody → Prop
  | .stored representation => IsPrimitive representation.text
  | .parts parts => ValidParts file parts
  | .choices choices =>
    2 ≤ choices.length ∧ (choices.map (·.tag.text)).Nodup ∧
      ∀ choice ∈ choices, ValidLowerName choice.tag.text ∧ ValidParts file choice.parts
  | .list item _ => ¬ IsPrimitive item.text ∧ (file.typeNamed? item.text).isSome
  | .range item => rangeItemOK file item.text = true

/-- T9: the types that have at least one value that can be written. A type stored as
a primitive has one; a type with parts has one when every part's type does; a type
with choices has one when every part of some choice does. -/
inductive Writable (file : File) : String → Prop where
  | stored {name : String} {t : TypeDecl} {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation → Writable file name
  | parts {name : String} {t : TypeDecl} {parts : List PartDecl} :
      file.typeNamed? name = some t → t.body = .parts parts →
      (∀ part ∈ parts, Writable file part.type.text) → Writable file name
  | choice {name : String} {t : TypeDecl} {choices : List ChoiceDecl} {choice : ChoiceDecl} :
      file.typeNamed? name = some t → t.body = .choices choices → choice ∈ choices →
      (∀ part ∈ choice.parts, Writable file part.type.text) → Writable file name
  | range {name : String} {t : TypeDecl} {item : Name} :
      file.typeNamed? name = some t → t.body = .range item → Writable file name
  | list {name : String} {t : TypeDecl} {item : Name} {nonEmpty : Bool} :
      file.typeNamed? name = some t → t.body = .list item nonEmpty →
      (nonEmpty = true → Writable file item.text) → Writable file name

/-- The names built into the language (notebook: reference/effects), which no type
may take (M12). -/
def builtinNames : List String := []


/-- An ASCII digit, `0` to `9`. -/
def IsDigit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- A number literal: one or more ASCII digits, after `-` for a negative one. -/
def IsNumeral (text : String) : Prop :=
  (text.toList ≠ [] ∧ ∀ c ∈ text.toList, IsDigit c) ∨
    ∃ digits, text.toList = '-' :: digits ∧ digits ≠ [] ∧ ∀ c ∈ digits, IsDigit c

/-- The smallest `int`, as Java's. -/
def intMin : Int := -2147483648

/-- The largest `int`, as Java's. -/
def intMax : Int := 2147483647

/-- The endpoints of a signed 64-bit integer. -/
def longMin : Int := -9223372036854775808

def longMax : Int := 9223372036854775807

def integerMin (representation : String) : Int :=
  if representation == "long" then longMin else intMin

def integerMax (representation : String) : Int :=
  if representation == "long" then longMax else intMax

/-- Digits, after an optional `-`. -/
def signedDigits (text : String) : Bool :=
  match text.toList with
  | '-' :: digits => !digits.isEmpty && digits.all (fun c => '0' ≤ c && c ≤ '9')
  | digits => !digits.isEmpty && digits.all (fun c => '0' ≤ c && c ≤ '9')

/-- A declared range (T12): on a type stored as `int` or `long`, with integer
endpoints, the first below the last, every value in it fitting the representation. -/
def limitsOK (t : TypeDecl) : Bool :=
  match t.limits, t.body with
  | none, _ => true
  | some (lo, hi), .stored r =>
    (r.text == "int" || r.text == "long") && signedDigits lo.text && signedDigits hi.text &&
      decide (integerMin r.text ≤ lo.text.toInt!) && decide (lo.text.toInt! < hi.text.toInt!) &&
      decide (hi.text.toInt! ≤ integerMax r.text + 1)
  | some (lo, hi), .list _ nonEmpty =>
    signedDigits lo.text && signedDigits hi.text && decide (0 ≤ lo.text.toInt!) &&
      decide (max lo.text.toInt! (if nonEmpty then 1 else 0) < hi.text.toInt!) &&
      decide (hi.text.toInt! ≤ longMax + 1)
  | some _, _ => false

/-- A bounded list's effective lower bound includes its explicit nonempty restriction. -/
def TypeDecl.lengthBounds? (t : TypeDecl) : Option (Int × Int) :=
  match t.body, t.limits with
  | .list _ nonEmpty, some (lo, hi) => some (max lo.text.toInt! (if nonEmpty then 1 else 0), hi.text.toInt!)
  | _, _ => none

/-- Every length in this interval must fit the result's storage and its declared range. -/
def TypeDecl.countFits (result : TypeDecl) (lower upper : Int) : Bool :=
  match result.body with
  | .stored rep => (rep.text == "int" || rep.text == "long") &&
      decide (integerMin rep.text ≤ lower) && decide (upper ≤ integerMax rep.text + 1) &&
      result.admits lower && result.admits (upper - 1)
  | _ => false

/-- The private projection must both name a result type and fit that type for every possible length. -/
def File.countPartResult? (file : File) (list : TypeDecl) (part : String) : Option String := do
  let result ← countPartType? part
  let declaration ← file.typeNamed? result
  let (lower, upper) ← list.lengthBounds?
  if declaration.countFits lower upper then some result else none

/-- Append can preserve an unrestricted list's type without proving room for an extra item. -/
def File.unboundedLength (file : File) (type : String) : Bool :=
  (file.typeNamed? type).any fun t => t.limits.isNone

/-- An operation that can leave a range: `+` or `-`. -/
def leavesRange (o : OpSym) : Bool := o.op == .plus || o.op == .minus || o.op == .divide || o.op == .times

/-- A type with a range declares no `+` or `-` (O2): every value it holds stays in
its range. -/
def rangedOpsOK (file : File) (t : TypeDecl) : Bool :=
  t.limits.isNone || file.ops.all fun d =>
    d.type.text != t.name.text ||
      match d.form with
      | .short ops => ops.all (!leavesRange ·)
      | .defined .. => true

/-- A type declaration: a valid name (T3) that is not built in (M12), a valid
body, a valid range (T12), and no operation that leaves its range (O2). -/
def ValidTypeDecl (file : File) (t : TypeDecl) : Prop :=
  ValidTypeName t.name.text ∧ t.name.text ∉ builtinNames ∧ ValidBody file t.body ∧
    limitsOK t = true ∧ rangedOpsOK file t = true


/-- The type of a name in scope: a parameter of the `op` being defined, from `env`,
or else a top-level value. -/
def nameType (file : File) (env : List (String × String)) (name : String) : Option String :=
  match env.lookup name with
  | some type => some type
  | none => (file.values.find? (·.name.text == name)).map (·.type.text)

/-- Each type's operations, as declared on every `op` line, in order. -/
def File.declaredOps (file : File) : List (String × Op) :=
  file.ops.flatMap fun d => d.symbols.map fun o => (d.type.text, o.op)

/-- The type reached by following parts from a type: `Point` then `x` is `Meters`. -/
def followParts (file : File) : String → List Name → Option String
  | type, [] => some type
  | type, part :: parts =>
    match file.typeNamed? type with
    | some { body := .parts ps, .. } =>
      match ps.find? (·.name.text == part.text) with
      | some p => followParts file p.type.text parts
      | none => none
    | some { body := .range item, .. } =>
      if part.text == "start" || part.text == "end" then followParts file item.text parts else none
    | some (t@{ body := .list item _, .. }) =>
      if part.text == "first" && file.declaredOps.contains (type, .first) then
        followParts file item.text parts
      else match file.countPartResult? t part.text with
      | some countType => followParts file countType parts
      | none => none
    | _ => none

/-- The choice of this tag, when the type of this name has choices. -/
def choiceOf? (file : File) (type tag : String) : Option ChoiceDecl :=
  match file.typeNamed? type with
  | some { body := .choices choices, .. } => Match.choiceFor choices tag
  | _ => none

/-- The names in scope and the choice known for each matched name. -/
structure ValueScope where
  values : List (String × String)
  choices : List (String × ChoiceDecl) := []
  /-- Exclusive length bounds established for individual immutable paths. -/
  listUpperBounds : List (List String × Int) := []
  /-- Paths whose iteration has reached a body, so at least one item exists. -/
  nonEmptyLists : List (List String) := []

/-- A new binding hides an earlier binding and its choice. -/
def ValueScope.bind (scope : ValueScope) (name type : String) : ValueScope :=
  { values := (name, type) :: scope.values, choices := scope.choices.filter (·.1 != name),
    listUpperBounds := scope.listUpperBounds.filter (·.1.head? != some name),
    nonEmptyLists := scope.nonEmptyLists.filter (·.head? != some name) }

/-- Read the exact immutable list path from a compiler-generated count projection. -/
private def countedPath? : Value → Option (List String)
  | .path head parts => do
    let last ← parts.getLast?
    if isCountPart last.text then some (head.text :: parts.dropLast.map (·.text)) else none
  | _ => none

/-- An exclusive upper bound when the count is the left operand. -/
private def countUpperBound? (op : Op) (holds : Bool) (limit : Int) : Option Int :=
  match op, holds with
  | .less, true | .greaterEqual, false => some limit
  | .lessEqual, true | .greater, false | .equal, true | .notEqual, false => some (limit + 1)
  | _, _ => none

private def reverseOrdering : Op → Op
  | .less => .greater
  | .lessEqual => .greaterEqual
  | .greater => .less
  | .greaterEqual => .lessEqual
  | op => op

/-- Only a comparison of a counted path with a literal gives a length fact. -/
def ValueScope.assumeListLength (scope : ValueScope) (op : Op) (left right : Value)
    (holds : Bool) : ValueScope :=
  let fact : Option (List String × Int) :=
    match left, right with
    | count, .number digits _ => do
      let path ← countedPath? count
      let upper ← countUpperBound? op holds digits.toInt!
      some (path, upper)
    | .number digits _, count => do
      let path ← countedPath? count
      let upper ← countUpperBound? (reverseOrdering op) holds digits.toInt!
      some (path, upper)
    | _, _ => none
  match fact with
  | some checked => { scope with listUpperBounds := checked :: scope.listUpperBounds }
  | none => scope

/-- The original length is strictly below the exclusive limit minus one. -/
def ValueScope.hasAppendRoom (scope : ValueScope) (file : File) (type : String) (target : Value) : Bool :=
  match target, (file.typeNamed? type).bind TypeDecl.lengthBounds? with
  | .path head parts, some (_, upper) =>
    scope.listUpperBounds.any fun (path, bound) => path == (head.text :: parts.map (·.text)) && decide (bound < upper)
  | _, _ => false

/-- Ordinary append expressions are checked against their result list's declared length. -/
def File.appendLengthAdmitted (file : File) (type : String) (length : Nat) : Bool :=
  (file.typeNamed? type).any fun t => t.admits (length + 1)

/-- Only an immutable path can carry an iteration witness. -/
def ValueScope.observeListItem (scope : ValueScope) (collection : Value) : ValueScope :=
  match collection with
  | .path head parts => { scope with nonEmptyLists := (head.text :: parts.map (·.text)) :: scope.nonEmptyLists }
  | _ => scope

def ValueScope.hasListItem (scope : ValueScope) (value : Value) : Bool :=
  match value with
  | .path head parts => scope.nonEmptyLists.contains (head.text :: parts.map (·.text))
  | _ => false

/-- A list emptiness test compares a path with the literal empty list. -/
def isListEmptyTest (op : Op) (left right : Value) : Bool :=
  match left, right with
  | .path .., .list [] _ => op == .equal
  | _, _ => false

/-- Once zero is excluded, the original length interval must fit the destination. -/
def TypeDecl.narrowsNonempty (source target : TypeDecl) : Bool :=
  match source.body, target.body with
  | .list item _, .list targetItem true => source.mapItems.isNone && source.isSet == target.isSet && item.text == targetItem.text &&
    match target.lengthBounds? with
    | none => true
    | some (targetLower, targetUpper) =>
      match source.lengthBounds? with
      | some (lower, upper) => decide (targetLower ≤ max lower 1) && decide (upper ≤ targetUpper)
      | none => false
  | _, _ => false

/-- An arm makes one choice known for its subject. -/
def ValueScope.select (scope : ValueScope) (file : File) (subject tag : Name) : ValueScope :=
  match (nameType file scope.values subject.text).bind (choiceOf? file · tag.text) with
  | some choice => { scope with choices := (subject.text, choice) :: scope.choices }
  | none => { scope with choices := scope.choices.filter (·.1 != subject.text) }

/-- The type of a path through a name, starting with the active choice's parts
when the name is matched. The name on its own still has its declared type. -/
def ValueScope.follow (scope : ValueScope) (file : File) (head : Name) (parts : List Name) :
    Option String :=
  match parts, scope.choices.lookup head.text with
  | part :: rest, some choice =>
    (choice.parts.find? (·.name.text == part.text)).bind (fun field => followParts file field.type.text rest)
  | _, _ => (nameType file scope.values head.text).bind (followParts file · parts)

theorem ValueScope.follow_empty (file : File) (env : List (String × String)) (head : Name)
    (parts : List Name) : (ValueScope.mk env [] [] []).follow file head parts =
      (nameType file env head.text).bind (followParts file · parts) := by
  cases parts <;> rfl

/-- Selecting a choice leaves the subject's declared type in scope. -/
theorem ValueScope.select_subject_type (scope : ValueScope) (file : File) (subject tag : Name) :
    (scope.select file subject tag).follow file subject [] = scope.follow file subject [] := by
  simp only [ValueScope.follow]
  unfold ValueScope.select
  split <;> rfl

/-- After selection, a subject's path must start in the selected choice's parts. -/
theorem ValueScope.select_follow (scope : ValueScope) (file : File) (subject tag part : Name)
    (rest : List Name) (choice : ChoiceDecl)
    (found : (nameType file scope.values subject.text).bind (choiceOf? file · tag.text) = some choice) :
    (scope.select file subject tag).follow file subject (part :: rest) =
      (choice.parts.find? (·.name.text == part.text)).bind (fun field => followParts file field.type.text rest) := by
  simp [ValueScope.select, found, ValueScope.follow, List.lookup_cons]

/-- O4: the type declares this operation, on some `op` line. -/
def Declares (file : File) (type : String) (op : Op) : Prop :=
  ∃ d ∈ file.ops, d.type.text = type ∧ op ∈ d.symbols.map (·.op)

/-- The type of a value a type's function is called on, `price` in
`price.doubled()`: a name in scope or a top-level value and the parts it follows,
a call, or another type's function's call. A literal has none: its type is the
one its place expects. -/
def Value.typeOf? (file : File) (env : List (String × String)) : Value → Option String
  | .path head names => (nameType file env head.text).bind (followParts file · names)
  | .call fn _ => (file.fnNamed? fn.text).map (·.result.text)
  | .listAppend _ _ _ receiver => some receiver
  | .method _ fn _ receiver => (file.fnNamed? (methodKey receiver fn.text)).map (·.result.text)
  | _ => none

/-- A receiver's type, taking the parts of an active match arm into account. -/
def ValueScope.typeOf? (scope : ValueScope) (file : File) : Value → Option String
  | .path subject parts => scope.follow file subject parts
  | value => Value.typeOf? file scope.values value

theorem ValueScope.typeOf_empty (file : File) (env : List (String × String)) (value : Value) :
    (ValueScope.mk env [] [] []).typeOf? file value = Value.typeOf? file env value := by
  cases value with
  | path head parts => cases parts <;> rfl
  | _ => rfl

/-- In the total fragment a divisor must be a nonzero literal. -/
def literalDivisionOK (op : Op) (right : Value) : Bool :=
  if op == .divide then
    match right with
    | .number text _ => text.toInt! != 0
    | _ => false
  else true

mutual
/-- V3, V5, O4, O6, O7 and O9: the value fits the type of this name, with `env` the
parameters in scope. A number fits a type stored as `int` when it is in its range;
parts fit a type with parts when they are its parts, in order, each fitting its
type; a tag fits a type with choices when it is one of its tags, with that choice's
parts, in order, each fitting its type. A name alone is a tag when the type has a
choice of that tag; otherwise it is a name in scope, and with the parts it follows,
it must have the type. A sum or difference fits a type that declares the operation
when both sides fit it. A call fits a function's result type when it names a
function that is no entry point (F5), with values that fit its parameters (F6). -/
inductive Fits (file : File) (test : Bool) (env : List (String × String)) : Value → String → Prop where
  | number {text : String} {position : Position} {name : String} {t : TypeDecl}
      {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation →
      (representation.text = "int" ∨ representation.text = "long") → IsNumeral text →
      integerMin representation.text ≤ text.toInt! → text.toInt! ≤ integerMax representation.text →
      t.admits text.toInt! = true → (test = false → file.platformDir? name ≠ some .in) →
      Fits file test env (.number text position) name
  | decimal {text : String} {position : Position} {name : String} {t : TypeDecl}
      {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation →
      representation.text = "double" → (test = false → file.platformDir? name ≠ some .in) →
      Fits file test env (.decimal text position) name
  | text {text : String} {position : Position} {name : String} {t : TypeDecl}
      {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation →
      representation.text = "string" → (test = false → file.platformDir? name ≠ some .in) →
      Fits file test env (.text text position) name
  | parts {fields : List (Name × Value)} {position : Position} {name : String} {t : TypeDecl}
      {parts : List PartDecl} :
      file.typeNamed? name = some t → t.body = .parts parts → (test = false → file.platformDir? name ≠ some .in) →
      FitsParts file test env fields parts →
      Fits file test env (.parts fields position) name
  | tag {tag : Name} {fields : List (Name × Value)} {name : String} {t : TypeDecl}
      {choices : List ChoiceDecl} {choice : ChoiceDecl} :
      file.typeNamed? name = some t → t.body = .choices choices →
      choices.find? (·.tag.text == tag.text) = some choice → (test = false → file.platformDir? name ≠ some .in) →
      FitsParts file test env fields choice.parts → Fits file test env (.tag tag fields) name
  | tagAlone {tag : Name} {name : String} {choice : ChoiceDecl} :
      choiceOf? file name tag.text = some choice → choice.parts = [] →
      (test = false → file.platformDir? name ≠ some .in) → Fits file test env (.path tag []) name
  | path {head : Name} {parts : List Name} {name type : String} :
      (parts = [] → choiceOf? file name head.text = none) →
      nameType file env head.text = some type → followParts file type parts = some name →
      Fits file test env (.path head parts) name
  | binary {op : OpSym} {left right : Value} {name : String} :
      Declares file name op.op → (op.op.onList || op.op.isComparison) = false → Fits file test env left name →
      Fits file test env right name →
      literalDivisionOK op.op right = true → Fits file test env (.binary op left right) name
  | call {fn : Name} {arguments : List Value} {name : String} {f : FnDecl} :
      file.fnNamed? fn.text = some f → f.entry = false → f.result.text = name →
      FitsArgs file test env arguments f.params →
      Fits file test env (.call fn arguments) name
  | range {start upper : Value} {position : Position} {name item : String} :
      file.rangeItem? name = some item → literalRangeOrder start upper = some true →
      Fits file test env start item → Fits file test env upper item →
      (test = false → file.platformDir? name ≠ some .in) →
      Fits file test env (.range start upper position) name
  | list {items : List Value} {position : Position} {name : String} {t : TypeDecl} {item : Name}
      {nonEmpty : Bool} :
      file.typeNamed? name = some t → t.body = .list item nonEmpty →
      (nonEmpty = true → items ≠ []) → t.admits items.length = true → t.collectionLiteralOK items = true → FitsItems file test env items item.text →
      (test = false → file.platformDir? name ≠ some .in) →
      Fits file test env (.list items position) name
  | listAppend {target item : Value} {name : Name} {type itemType : String} :
      file.listItem? type = some itemType → file.unboundedLength type = true →
      Fits file test env target type → Fits file test env item itemType →
      (test = false → file.platformDir? type ≠ some .in) →
      Fits file test env (.listAppend target item name type) type
  | method {target : Value} {fn : Name} {arguments : List Value} {receiver name : String} {f : FnDecl}
      {recv : ParamDecl} {params : List ParamDecl} :
      Value.typeOf? file env target = some receiver →
      file.fnNamed? (methodKey receiver fn.text) = some f → f.method = true → f.entry = false →
      f.result.text = name → f.params = recv :: params → recv.type.text = receiver →
      Fits file test env target receiver → FitsArgs file test env arguments params →
      Fits file test env (.method target fn arguments receiver) name

/-- A list's items, each fitting the item type. -/
inductive FitsItems (file : File) (test : Bool) (env : List (String × String)) : List Value → String → Prop where
  | nil {type : String} : FitsItems file test env [] type
  | cons {v : Value} {vs : List Value} {type : String} :
      Fits file test env v type → FitsItems file test env vs type → FitsItems file test env (v :: vs) type

/-- The parts given are the parts declared, in order, each fitting its type. -/
inductive FitsParts (file : File) (test : Bool) (env : List (String × String)) :
    List (Name × Value) → List PartDecl → Prop where
  | nil : FitsParts file test env [] []
  | cons {name : Name} {value : Value} {fields : List (Name × Value)} {part : PartDecl}
      {parts : List PartDecl} :
      name.text = part.name.text → Fits file test env value part.type.text →
      FitsParts file test env fields parts → FitsParts file test env ((name, value) :: fields) (part :: parts)

/-- A call's values (F6): one for each parameter, in order, each fitting its type. -/
inductive FitsArgs (file : File) (test : Bool) (env : List (String × String)) :
    List Value → List ParamDecl → Prop where
  | nil : FitsArgs file test env [] []
  | cons {value : Value} {values : List Value} {param : ParamDecl} {params : List ParamDecl} :
      Fits file test env value param.type.text → FitsArgs file test env values params →
      FitsArgs file test env (value :: values) (param :: params)
end

/-- A value declaration: a valid name (V1), a type that is no primitive (T2) and is
declared (V4), and a value that fits it (V3, V5). -/
def ValidValueDecl (file : File) (v : ValueDecl) : Prop :=
  ValidLowerName v.name.text ∧ ¬ IsPrimitive v.type.text ∧
    (file.typeNamed? v.type.text).isSome ∧ Fits file false [] v.value v.type.text

/-- What an `op` line's type allows (O2): the short form on a type stored as `int`,
the defined form on a type with parts, and `==` and `!=` alone on a type stored as
`string` or with choices. -/
def FormFits : TypeBody → OpForm → Prop
  | .stored r, .short ops =>
    (r.text = "int" ∧ ∀ o ∈ ops, o.op.onList = false) ∨
    (r.text = "long" ∧ ∀ o ∈ ops, ((o.op == .plus || o.op == .minus || o.op == .divide || o.op == .times) || o.op.isComparison) = true) ∨
    (r.text = "string" ∧ ∀ o ∈ ops, o.op.isEquality = true)
  | .list _ nonEmpty, .short ops => ∀ o ∈ ops, o.op.grantedOnList = true ∧ (o.op = .first → nonEmpty = true)
  | .choices _, .short ops => ∀ o ∈ ops, o.op.isEquality = true
  | .parts _, .defined o .. => (o.op.isComparison || o.op.onList || o.op == .divide || o.op == .times) = false
  | _, _ => False

/-- A parameter's name (O5): a valid name, or `_` for a parameter that is never
read (U7). -/
def ValidParamName (name : String) : Prop := name = "_" ∨ ValidLowerName name

/-- The parameters of a defined operation (O5): valid names, and not the same,
unless both are `_`. A parameter may hide a top-level value of the same name. -/
def ValidParams (left right : Name) : Prop :=
  ValidParamName left.text ∧ ValidParamName right.text ∧
    (left.text = right.text → left.text = "_")

mutual
/-- Every name a value starts a path with, `a` in `a.x + 1`, as written. -/
def Value.heads : Value → List Name
  | .number .. => []
  | .decimal .. => []
  | .text .. => []
  | .parts fields _ => Value.fieldHeads fields
  | .tag _ fields => Value.fieldHeads fields
  | .path head _ => [head]
  | .binary _ left right => Value.heads left ++ Value.heads right
  | .call _ arguments => Value.argHeads arguments
  | .range left right _ => Value.heads left ++ Value.heads right
  | .list items _ => Value.argHeads items
  | .listAppend target item _ _ => Value.heads target ++ Value.heads item
  | .method target _ arguments _ => Value.heads target ++ Value.argHeads arguments
  | .matchValue subject _ _ _ => [subject]
  | .matchCall _ args _ _ => Value.argHeads args
  | .forValue _ collection _ _ initial _ _ => Value.heads collection ++ Value.heads initial
  | .ifValue _ left right _ _ _ _ => Value.heads left ++ Value.heads right
  | .convert _ value => Value.heads value

/-- The names the given parts' values start paths with. -/
def Value.fieldHeads : List (Name × Value) → List Name
  | [] => []
  | (_, value) :: fields => Value.heads value ++ Value.fieldHeads fields

/-- The names a call's values start paths with. -/
def Value.argHeads : List Value → List Name
  | [] => []
  | value :: values => Value.heads value ++ Value.argHeads values
end

/-- An `op` line: its type is declared (O1) and allows its form (O2); a defined
operation has valid parameters (O5) and never reads `_` (O5), and its result, with
both parameters of the type, fits the type. -/
def ValidOpDecl (file : File) (d : OpDecl) : Prop :=
  ∃ t, file.typeNamed? d.type.text = some t ∧ FormFits t.body d.form ∧
    match d.form with
    | .short _ => True
    | .defined _ left right body =>
      ValidParams left right ∧ (∀ head ∈ body.heads, head.text ≠ "_") ∧
        Fits file false [(left.text, d.type.text), (right.text, d.type.text)] body d.type.text

/-- What a value or a defined operation is worked out from. -/
inductive Node where
  /-- The top-level value of this name. -/
  | value (name : String)
  /-- The operation a type defines. -/
  | op (type : String) (op : Op)
  /-- The function of this name. -/
  | fn (name : String)
  deriving DecidableEq, Repr

/-- The operation a type defines with the defined form: the first such `op` line's
parameters and result. -/
def File.definedOp? (file : File) (type : String) (op : Op) : Option (Name × Name × Value) :=
  file.ops.findSome? fun d =>
    match d.form with
    | .defined o left right body =>
      if d.type.text == type && o.op == op then some (left, right, body) else none
    | .short _ => none

/-- The types of a type's parts, in order; none for a type without parts. -/
def File.partTypes (file : File) (type : String) : List String :=
  match file.typeNamed? type with
  | some { body := .parts ps, .. } => ps.map (·.type.text)
  | _ => []

/-- The types of a function's parameters, in order; none for a name no function has. -/
def File.paramTypes (file : File) (fn : String) : List String :=
  match file.fnNamed? fn with
  | some f => f.params.map (·.type.text)
  | none => []

/-- Named lists and ranges both expose their declared item type to iteration. -/
def File.iterationItem? (file : File) (type : String) : Option String :=
  (file.listItem? type).orElse fun _ => file.rangeItem? type

/-- The types of the parts of a type's choice, in order. -/
def File.choicePartTypes (file : File) (type tag : String) : List String :=
  match choiceOf? file type tag with
  | some c => c.parts.map (·.type.text)
  | none => []

mutual
/-- What a value depends on, given the type it must have and the parameters in
scope: each top-level value it names, and each operation it uses. -/
def Value.deps (file : File) (params : List String) : Value → String → List Node
  | .number .., _ => []
  | .decimal .., _ => []
  | .text .., _ => []
  | .parts fields _, type => Value.fieldDeps file params fields (file.partTypes type)
  | .tag tg fields, type => Value.fieldDeps file params fields (file.choicePartTypes type tg.text)
  | .path head names, type =>
    if params.contains head.text then []
    else if names.isEmpty && (choiceOf? file type head.text).isSome then []
    else [.value head.text]
  | .binary sym left right, type =>
    .op type sym.op :: (Value.deps file params left type ++ Value.deps file params right type)
  | .call fn arguments, _ =>
    .fn fn.text :: Value.argDeps file params arguments (file.paramTypes fn.text)
  | .range left right _, type =>
    let item := (file.rangeItem? type).getD ""
    Value.deps file params left item ++ Value.deps file params right item
  | .list items _, type =>
    Value.argDeps file params items (items.map fun _ => (file.listItem? type).getD "")
  | .listAppend target item _ receiver, _ =>
    Value.deps file params target receiver ++ Value.deps file params item ((file.listItem? receiver).getD "")
  | .method target fn arguments receiver, _ =>
    .fn (methodKey receiver fn.text) :: (Value.deps file params target receiver ++
      Value.argDeps file params arguments ((file.paramTypes (methodKey receiver fn.text)).drop 1))
  | .forValue item collection collectionType accumulator initial body _, type =>
    Value.deps file params collection collectionType ++ Value.deps file params initial type ++
      Value.branchDeps file (accumulator.text :: item.text :: params) body type
  | .ifValue op left right operandType yes no _, type =>
    .op operandType op.op :: (Value.deps file params left operandType ++ Value.deps file params right operandType ++
      Value.branchDeps file params yes type ++ Value.branchDeps file params no type)
  | .matchValue subject _ arms _, type =>
    (if params.contains subject.text then [] else [.value subject.text]) ++
      Value.armDeps file params arms type
  | .matchCall fn args arms _, type =>
    .fn fn.text :: Value.argDeps file params args (file.paramTypes fn.text) ++
      Value.armDeps file params arms type
  | .convert target value, _ => Value.deps file params value (file.conversionOperandType target.text)
termination_by value _ => sizeOf value

/-- What given parts depend on, each at the type of the part in its place. -/
def Value.fieldDeps (file : File) (params : List String) :
    List (Name × Value) → List String → List Node
  | [], _ => []
  | (_, value) :: fields, type :: types =>
    Value.deps file params value type ++ Value.fieldDeps file params fields types
  | (_, value) :: fields, [] =>
    Value.deps file params value "" ++ Value.fieldDeps file params fields []
termination_by fields _ => sizeOf fields

/-- What a call's values depend on, each at its parameter's type. -/
def Value.argDeps (file : File) (params : List String) : List Value → List String → List Node
  | [], _ => []
  | value :: values, type :: types =>
    Value.deps file params value type ++ Value.argDeps file params values types
  | value :: values, [] => Value.deps file params value "" ++ Value.argDeps file params values []
termination_by values _ => sizeOf values

/-- A branch has the dependencies of its local steps and final result. -/
def Value.branchDeps (file : File) (scope : List String) : ConditionalBranch Value → String → List Node
  | ⟨none, value⟩, type => Value.deps file scope value type
  | ⟨some steps, value⟩, type => stepsDeps file value type scope steps
termination_by branch _ => sizeOf branch

/-- Every arm contributes its dependencies, with its own local bindings. -/
def Value.armDeps (file : File) (scope : List String) : List (MatchArm Value) → String → List Node
  | [], _ => []
  | ⟨_, none, value⟩ :: arms, type =>
    Value.deps file scope value type ++ Value.armDeps file scope arms type
  | ⟨_, some steps, value⟩ :: arms, type =>
    stepsDeps file value type scope steps ++ Value.armDeps file scope arms type
termination_by arms _ => sizeOf arms

/-- What a function's steps and its `return` depend on, with `scope` the names in
scope that are no top-level values: its parameters and the values declared so far. -/
def stepsDeps (file : File) (returnValue : Value) (result : String) :
    List String → List Step → List Node
  | scope, [] => returnValue.deps file scope result
  | scope, .bind name type value :: steps =>
    value.deps file scope type.text ++ stepsDeps file returnValue result (name.text :: scope) steps
  | scope, .call _ _ arguments :: steps =>
    Value.argDeps file scope arguments [] ++ stepsDeps file returnValue result scope steps
  | scope, .ask name _ _ _ arguments :: steps =>
    Value.argDeps file scope arguments [] ++ stepsDeps file returnValue result (name.text :: scope) steps
termination_by _ steps => sizeOf returnValue + sizeOf steps
end

/-- What a node depends on: the value's own, the defined operation's result's, or
the function's body's. A node that nothing declares depends on nothing. -/
def Node.deps (file : File) : Node → List Node
  | .value name =>
    match file.values.find? (·.name.text == name) with
    | some v => v.value.deps file [] v.type.text
    | none => []
  | .op type wanted =>
    match file.definedOp? type wanted with
    | some (left, right, body) => body.deps file [left.text, right.text] type
    | none => []
  | .fn name =>
    match file.fnNamed? name with
    | some f =>
      if f.entry then [] else stepsDeps file f.returnValue f.result.text (f.params.map (·.name.text)) f.steps
    | none => []

/-- The nodes a file declares: its values, then its defined operations, then its
functions that are no entry points. -/
def File.nodes (file : File) : List Node :=
  file.values.map (fun v => .value v.name.text) ++
    file.ops.filterMap (fun d =>
      match d.form with
      | .defined o _ _ _ => some (.op d.type.text o.op)
      | .short _ => none) ++
    file.fns.filterMap fun f => if f.entry then none else some (.fn f.name.text)

/-- `a` is one of what `b` depends on. -/
def DependsOn (file : File) (a b : Node) : Prop := a ∈ b.deps file

/-- A platform argument is a name or part in scope with the parameter's type.
The active match arm determines which parts the matched name exposes. -/
def ScopedArgFits (file : File) (scope : ValueScope) (type : String) : Value → Prop
  | .path head parts => ∃ t, nameType file scope.values head.text = some t ∧
      ∃ t', scope.follow file head parts = some t' ∧ (type = "any" ∨ t' = type)
  | _ => False

/-- The unrefined form of platform argument checking in an ordinary function step. -/
def ArgFits (file : File) (env : List (String × String)) (type : String) : Value → Prop
  | .path head parts => ∃ t, nameType file env head.text = some t ∧
      ∃ t', followParts file t parts = some t' ∧ (type = "any" ∨ t' = type)
  | _ => False

/-- A call's values (M9): one for each parameter, each fitting its parameter. -/
def ArgsFit (file : File) (env : List (String × String)) (params : List ParamDecl)
    (arguments : List Value) : Prop :=
  params.length = arguments.length ∧
    ∀ pa ∈ params.zip arguments, ArgFits file env pa.1.type.text pa.2

/-- A call names an operation of its contract (M8), with values that fit it (M9). A
contract the file does not declare is M4's. -/
def CallFits (file : File) (env : List (String × String)) (contract operation : String)
    (arguments : List Value) : Prop :=
  match file.contractNamed? contract with
  | some c =>
    match c.opNamed? operation with
    | some o => ArgsFit file env o.params arguments
    | none => False
  | none => True

/-- What a call answers is a value of this type: the operation's result. One the
file does not declare is M4's or M8's. -/
def AskFits (file : File) (contract operation type : String) : Prop :=
  match file.contractNamed? contract with
  | some c =>
    match c.opNamed? operation with
    | some o => o.result.text = type
    | none => True
  | none => True

/-- A call's answer is named for a value of the function's own, or `_`, which drops
it (V1, M11). -/
def AskName (env : List (String × String)) (name : String) : Prop :=
  name = "_" ∨ (ValidLowerName name ∧ name ∉ env.map (·.1))

/-- The values in scope after a call's answer: `_` adds none. -/
def askScope (env : List (String × String)) (name type : String) : List (String × String) :=
  if name = "_" then env else (name, type) :: env

/-- A call whose answer nothing takes is to an operation that returns nothing (M16):
an answer is taken with `let`, or dropped with `let _`. -/
def DropsNothing (file : File) (contract operation : String) : Prop :=
  match file.contractNamed? contract with
  | some c =>
    match c.opNamed? operation with
    | some o => o.result.text = "unit"
    | none => True
  | none => True

/-- A value given in a test's answer fits its parameter: as a call's value for an
`any` parameter (M9), and as any value of its type otherwise. -/
def AnswerArgFits (file : File) (env : List (String × String)) (type : String) (v : Value) : Prop :=
  (type = "any" ∧ ArgFits file env type v) ∨ (type ≠ "any" ∧ Fits file true env v type)

/-- A test's answer names an operation of a platform (M4, M8) that returns a value
(X5), with a value for each parameter, each fitting it, and a value of what it
returns. -/
def AnswerFits (file : File) (env : List (String × String)) (contract operation : String)
    (arguments : List Value) (value : Value) : Prop :=
  ∃ c o, file.contractNamed? contract = some c ∧ c.opNamed? operation = some o ∧
    o.result.text ≠ "unit" ∧ o.params.length = arguments.length ∧
    (∀ pa ∈ o.params.zip arguments, AnswerArgFits file env pa.1.type.text pa.2) ∧
    Fits file true env value o.result.text

/-- A function's steps, in order, with `needs` its needs, `result` its result type,
and `env` its parameters and the values it has declared so far. A value's name is
valid (V1) and not one already in `env` (M11), though it may hide a top-level
value; its type is declared and no primitive (T2, V4); and its value fits it,
seeing only what is declared before it. A call is to a declared contract (M4),
which the function needs (M6), and to one of its operations (M8), with values that
fit it (M9). After the steps, what the function returns fits its result, seeing
every value it has declared. -/
def ValidSteps (file : File) (needs : List String) (result : String) (returnValue : Value) :
    List (String × String) → List Step → Prop
  | env, [] => Fits file false env returnValue result
  | env, .bind name type value :: steps =>
    ValidLowerName name.text ∧ name.text ∉ env.map (·.1) ∧ ¬ IsPrimitive type.text ∧
      (file.typeNamed? type.text).isSome ∧ Fits file false env value type.text ∧
      ValidSteps file needs result returnValue ((name.text, type.text) :: env) steps
  | env, .call contract operation arguments :: steps =>
    (file.contractNamed? contract.text).isSome ∧ contract.text ∈ needs ∧
      CallFits file env contract.text operation.text arguments ∧
      DropsNothing file contract.text operation.text ∧
      ValidSteps file needs result returnValue env steps
  | env, .ask name type contract operation arguments :: steps =>
    AskName env name.text ∧ ¬ IsPrimitive type.text ∧
      (file.typeNamed? type.text).isSome ∧
      (file.contractNamed? contract.text).isSome ∧ contract.text ∈ needs ∧
      CallFits file env contract.text operation.text arguments ∧
      AskFits file contract.text operation.text type.text ∧
      ValidSteps file needs result returnValue (askScope env name.text type.text) steps

/-- A program's exit code (M3): an `out` platform type stored as `int` (notebook:
reference/effects#main). -/
def ExitCodeType (file : File) (name : String) : Prop :=
  (file.platformDir? name = some .out ∨ file.platformDir? name = some .inOut) ∧
    ∃ t r, file.typeNamed? name = some t ∧ t.body = .stored r ∧ r.text = "int"

/-- A function's parameters, each with its type: what is in scope when its body
starts. -/
def FnDecl.scope (f : FnDecl) : List (String × String) :=
  f.params.map fun p => (p.name.text, p.type.text)

/-- A type's function's own name, `doubled` in `Money.doubled`: its name after its
first parameter's type and `.`. A plain function's is its name. -/
def FnDecl.short (f : FnDecl) : String :=
  if f.method then
    match f.params with
    | recv :: _ => (f.name.text.drop (recv.type.text.length + 1)).toString
    | [] => f.name.text
  else f.name.text

/-- What a value of a type is followed by with a dot, as a part: its parts, and the
list operations granted it. -/
def File.memberNames (file : File) (type : String) : List String :=
  (match file.typeNamed? type with
    | some { body := .parts ps, .. } => ps.map (·.name.text)
    | _ => []) ++
  (file.declaredOps.filter (·.1 == type)).filterMap fun (_, op) =>
    if op.onList then some op.symbol else none

/-- A type's function (notebook: reference/functions#a-type-s-functions): its first
parameter is the value it belongs to, and it is named after that value's type,
`Money.doubled`; its own name is a value's (V1); the type is the program's own, no
platform's and no built-in (F8); it is no entry point (F9); and no part of the type
has its name (F10). -/
def ValidMethod (file : File) (f : FnDecl) : Prop :=
  ∃ recv rest, f.params = recv :: rest ∧ methodKey recv.type.text f.short = f.name.text ∧
    ValidLowerName f.short ∧ file.platformDir? recv.type.text = none ∧
    recv.type.text ∉ builtinNames ∧ f.entry = false ∧ f.short ∉ file.memberNames recv.type.text

/-- A function's name: a value's (V1), or, for a type's function, as `ValidMethod`
says. -/
def FnNameOK (file : File) (f : FnDecl) : Prop :=
  (f.method = true → ValidMethod file f) ∧ (f.method = false → ValidLowerName f.name.text)

/-- Comparisons apply to any named integer without requiring an operation. -/
def intBacked (file : File) (type : String) : Bool :=
  match file.typeNamed? type with
  | some { body := .stored r, .. } => r.text == "int" || r.text == "long"
  | _ => false

/-- A clause must compare the expected subject with a representable bound. -/
def File.integerStorage (file : File) (name : String) : String :=
  if file.isLong name then "long" else "int"

def ValidClauseLiteral (representation text : String) : Prop :=
  IsNumeral text ∧ integerMin representation ≤ text.toInt! ∧ text.toInt! ≤ integerMax representation

def ValidClause (representation subject : String) (parameter : Option String) : Option Predicate → Prop
  | none => True
  | some c => c.subject.text = subject ∧
      (∀ o ∈ c.offsets, ValidClauseLiteral representation o.amount.text) ∧
      (match c.parameter with
       | none => ValidClauseLiteral representation c.literal
       | some n => parameter = some n.text)

/-- Field equality compares one result field with a field of a named input. -/
def fieldClauseOK (file : File) (f : FnDecl) (c : Predicate) : Bool :=
    match c.fields, c.parameter with
    | some (out, input), some name =>
      let param := f.params.find? (·.name.text == name.text)
      let outType := followParts file f.result.text [out]
      let inType := param.bind fun p => followParts file p.type.text [input]
      !f.entry && c.subject.text == "result" && c.comparison == .eq &&
        c.offsets.isEmpty && outType.isSome && outType == inType &&
        (match c.addend, outType with
         | none, _ => true
         | some (.literal n), some ty =>
           intBacked file ty && n.text.toInt?.any (fun x =>
             integerMin (file.integerStorage ty) ≤ x && x ≤ integerMax (file.integerStorage ty))
         | some (.parameter n), some ty =>
           intBacked file ty && f.params.any (fun p => p.name.text == n.text && p.type.text == ty)
         | _, _ => false)
    | _, _ => false

/-- Only a pure method can require bounds on a receiver field plus its integer argument. -/
def sumClauseOK (file : File) (f : FnDecl) (c : Predicate) : Bool :=
  match f.params, c.sumField, c.addend with
  | [receiver, argument], some field, some (.parameter name) =>
    f.method && !f.entry && c.subject.text == receiver.name.text &&
      name.text == argument.name.text && followParts file receiver.type.text [field] == some argument.type.text &&
      intBacked file argument.type.text && c.literal.toInt?.isSome &&
      (c.comparison == .ge || c.comparison == .le)
  | _, _, _ => false

/-- A requirement that directly bounds an integer parameter. -/
def ValidNamedRequirement (file : File) (ps : List ParamDecl) (c : Predicate) : Prop :=
  ∃ p, ps.find? (·.name.text == c.subject.text) = some p ∧
    intBacked file p.type.text ∧ ValidClause (file.integerStorage p.type.text) p.name.text none (some c)

/-- A method with field sum requirements may also bound its integer argument directly. -/
def ValidMixedRequirement (file : File) (f : FnDecl) (c : Predicate) : Prop :=
  if c.sumField.isSome then sumClauseOK file f c = true
  else ValidNamedRequirement file f.params c

/-- The parameter a guarantee may compare the result with: the one it names, when
that parameter has the result's type. -/
def relationalParameter (f : FnDecl) (c : Predicate) : Option String :=
  c.parameter.bind fun n =>
    if f.params.any (fun p => p.name.text == n.text && p.type.text == f.result.text) then some n.text else none

/-- A record-returning method may also bound its one explicit argument directly. -/
def usesMixedRequirements (file : File) (f : FnDecl) : Bool :=
  f.pre.any (·.sumField.isSome) ||
    (f.method && !f.entry && f.params.length == 2 && !f.pre.isEmpty &&
      !(file.partTypes f.result.text).isEmpty)

/-- Whether a function's clauses follow the field-range rules: it bounds a record field
with a literal, `requires square.side >= 0` or `ensures result.side >= 1`, or it takes a
record and has only plain clauses (notebook: reference/verification, "A field's range"). -/
def usesFieldRanges (file : File) (f : FnDecl) : Bool :=
  f.pre.any (·.field.isSome) || f.post.any (·.field.isSome) ||
    -- A record parameter with plain clauses, `perimeter` promising `result >= 0`,
    -- unless a field sum or field equality gives the function its own rule.
    ((!f.pre.isEmpty || !f.post.isEmpty) && !f.pre.any (·.sumField.isSome) &&
      !f.post.any (·.fields.isSome) && f.params.any (fun p => !(file.partTypes p.type.text).isEmpty))

/-- The integer type of the parameter field a requirement bounds. -/
def requirementFieldType (file : File) (ps : List ParamDecl) (c : Predicate) : Option String :=
  c.field.bind fun field => (ps.find? (·.name.text == c.subject.text)).bind fun p =>
    (followParts file p.type.text (field :: c.fieldTail)).filter (intBacked file)

/-- The integer type of the result field a guarantee bounds. -/
def guaranteeFieldType (file : File) (f : FnDecl) (c : Predicate) : Option String :=
  c.field.bind fun field => (followParts file f.result.text [field]).filter (intBacked file)

def fieldLiteralType (file : File) (f : FnDecl) (c : Predicate) : Option String := do
  let p ← f.params.find? (·.name.text == c.subject.text)
  let field ← c.field
  followParts file p.type.text (field :: c.fieldTail)

mutual
/-- Literal comparisons do not evaluate bindings or operations. -/
def contractLiteral : Value → Bool
  | .text .. | .decimal .. | .number .. | .path _ [] => true
  | .tag _ parts | .parts parts _ => contractLiteralParts parts
  | .list values _ => contractLiteralItems values
  | _ => false
termination_by v => sizeOf v

def contractLiteralParts : List (Name × Value) → Bool
  | [] => true
  | (_, v) :: rest => contractLiteral v && contractLiteralParts rest
termination_by parts => sizeOf parts

def contractLiteralItems : List Value → Bool
  | [] => true
  | v :: rest => contractLiteral v && contractLiteralItems rest
termination_by items => sizeOf items
end

def ValidFieldLiteral (file : File) (f : FnDecl) (c : Predicate) (literal : Value) : Prop :=
  (c.comparison == .eq || c.comparison == .ne) = true ∧ contractLiteral literal = true ∧
    ∃ ty, fieldLiteralType file f c = some ty ∧ Fits file true [] literal ty

/-- In a function with field ranges, a requirement bounds an integer field of a
parameter, or an integer parameter itself. -/
def ValidRangeRequirement (file : File) (f : FnDecl) (c : Predicate) : Prop :=
  if c.sumField.isSome then sumClauseOK file f c = true
  else if let some literal := c.fieldLiteral then ValidFieldLiteral file f c literal
  else match c.field with
    | some _ =>
      match requirementFieldType file f.params c with
      | some ty => ValidClause (file.integerStorage ty) c.subject.text none (some c)
      | none => False
    | none => ValidNamedRequirement file f.params c

/-- In a function with field ranges, a guarantee bounds an integer field of the
result, or an integer result itself, with a literal. -/
def ValidRangeGuarantee (file : File) (f : FnDecl) (c : Predicate) : Prop :=
  if c.fields.isSome then fieldClauseOK file f c = true
  else match c.field with
    | some _ =>
      match guaranteeFieldType file f c with
      | some ty => ValidClause (file.integerStorage ty) "result" none (some c)
      | none => False
    | none => intBacked file f.result.text ∧
        ValidClause (file.integerStorage f.result.text) "result" none (some c)

/-- Numeric clauses apply to pure functions with an integer result. A requirement
names an integer parameter; a guarantee compares the result with a literal or a
parameter of its type. Field equality and field ranges have their own signature
rules (K1–K3). -/
def ValidClauses (file : File) (f : FnDecl) : Prop :=
  if usesFieldRanges file f then
    f.entry = false ∧ (∀ c ∈ f.pre, ValidRangeRequirement file f c) ∧
      (∀ c ∈ f.post, ValidRangeGuarantee file f c)
  else if usesMixedRequirements file f then
    (∀ c ∈ f.pre, ValidMixedRequirement file f c) ∧ (∀ c ∈ f.post, fieldClauseOK file f c = true)
  else if f.post.any (·.fields.isSome) then
    f.pre.isEmpty = true ∧ ∀ c ∈ f.post, fieldClauseOK file f c = true
  else if !f.pre.isEmpty || !f.post.isEmpty then
    match f.params with
    | [p] => f.entry = false ∧ intBacked file p.type.text ∧ intBacked file f.result.text ∧
        (∀ c ∈ f.pre, ValidClause (file.integerStorage p.type.text) p.name.text none (some c)) ∧
        (∀ c ∈ f.post, ValidClause (file.integerStorage f.result.text) "result"
          (if p.type.text == f.result.text then some p.name.text else none) (some c))
    | ps => f.entry = false ∧ intBacked file f.result.text ∧
        (∀ c ∈ f.pre, ValidNamedRequirement file ps c) ∧
        (∀ c ∈ f.post, ValidClause (file.integerStorage f.result.text) "result"
          (relationalParameter f c) (some c))
  else True

/-- A test's lines (notebook: reference/tests), with `env` its values so far and `ran`
whether it has called its entry point: each `let` as in a function, but checked as
the platform sees the file, so it may make what comes in (B2); then one call (X2),
to an entry point (F5, X2) other than `main` (X3), with a value for each parameter
(F6). -/
def ValidTestLines (file : File) : List (String × String) → Bool → List TestLine → Prop
  | _, ran, [] => ran = true
  | env, ran, .bind name type value :: lines =>
    ValidLowerName name.text ∧ name.text ∉ env.map (·.1) ∧ ¬ IsPrimitive type.text ∧
      (file.typeNamed? type.text).isSome ∧ Fits file true env value type.text ∧
      ValidTestLines file ((name.text, type.text) :: env) ran lines
  | env, ran, .run fn arguments :: lines =>
    ran = false ∧ (∃ f, file.fnNamed? fn.text = some f ∧ f.entry = true ∧
      FitsArgs file true env arguments f.params) ∧ ValidTestLines file env true lines
  | env, ran, .answer contract operation arguments value :: lines =>
    ran = false ∧ AnswerFits file env contract.text operation.text arguments value ∧
      ValidTestLines file env ran lines

/-- A test: a valid name (V1), and valid lines. -/
def ValidTest (file : File) (t : TestDecl) : Prop :=
  ValidLowerName t.name.text ∧ ValidTestLines file [] false t.lines

/-- A parameter of a contract's operation: a valid name (V1), of type `any` or a
declared type (C5). -/
def ValidParam (file : File) (p : ParamDecl) : Prop :=
  ValidLowerName p.name.text ∧ (p.type.text = "any" ∨ (file.typeNamed? p.type.text).isSome)

/-- An operation of a contract: a valid name (V1), valid parameters, each named once
(C3), returning `unit` or a declared type (C4). -/
def ValidContractOp (file : File) (o : ContractOpDecl) : Prop :=
  ValidLowerName o.name.text ∧ (∀ p ∈ o.params, ValidParam file p) ∧
    (o.params.map (·.name.text)).Nodup ∧
    (o.result.text = "unit" ∨ (file.typeNamed? o.result.text).isSome)

/-- A contract (notebook: reference/contracts): a valid type name (T3), not built in
nor a type's (C1), with valid operations, each named once (C2). -/
def ValidContractDecl (file : File) (c : ContractDecl) : Prop :=
  ValidTypeName c.name.text ∧ c.name.text ∉ builtinNames ∧
    c.name.text ∉ file.types.map (·.name.text) ∧
    (∀ o ∈ c.ops, ValidContractOp file o) ∧ (c.ops.map (·.name.text)).Nodup

-- #region used
/-- What a declaration can be used as (notebook: reference/effects#unused). -/
inductive Use where
  /-- A type, by its name. -/
  | type (name : String)
  /-- A tag a value can carry, by construction or from an input boundary. -/
  | choice (type tag : String)
  /-- A choice inspected by an arm. Handling a tag does not supply it. -/
  | handles (type tag : String)
  /-- A value supplied by an external caller or a platform operation. -/
  | input (type : String)
  /-- A value an entry point returns to its caller, which reads it. -/
  | output (type : String)
  /-- A part, by reading it: of a type with parts, or of the choice with this tag. -/
  | part (type : String) (tag : Option String) (part : String)
  /-- A top-level value, by its name. -/
  | value (name : String)
  /-- A value `main` declares, or a parameter, by its name. -/
  | inScope (name : String)
  /-- A type's operation, by `+` or `-` on a value of the type. -/
  | op (type : String) (op : Op)
  /-- A contract, by a function needing it. -/
  | contract (name : String)
  /-- An operation of a contract, by a call. -/
  | contractOp (contract operation : String)
  /-- A function, by a call. -/
  | fn (name : String)
  deriving DecidableEq, Repr

/-- The parts read by following parts from a value of this type: `x` in `p.x`. -/
def partReads (file : File) : String → List Name → List Use
  | _, [] => []
  | type, part :: rest =>
    match file.typeNamed? type with
    | some { body := .parts ps, .. } =>
      match ps.find? (·.name.text == part.text) with
      | some p => .part type none part.text :: partReads file p.type.text rest
      | none => []
    | some { body := .list item _, .. } =>
      if part.text == "first" then .op type .first :: partReads file item.text rest
      else []
    | _ => []

/-- The parts read by printing a value of this type: every part, of every choice,
and theirs in turn. `fuel` bounds the depth, for a type with a part of its own
type; the number of types is enough to reach every part. -/
def shows (file : File) : Nat → String → List Use
  | 0, _ => []
  | fuel + 1, type =>
    match file.typeNamed? type with
    | some { body := .parts ps, .. } =>
      ps.flatMap fun p => .part type none p.name.text :: shows file fuel p.type.text
    | some { body := .choices cs, .. } =>
      cs.flatMap fun c => c.parts.flatMap fun p =>
        .part type (some c.tag.text) p.name.text :: shows file fuel p.type.text
    | some { body := .list item _, .. } => shows file fuel item.text
    | _ => []

/-- The choice without parts a comparison names, `done` in `task.state == done`: a tag
the value is tested for, not a value the program makes. -/
def comparedChoice? (file : File) (type : String) : Value → Option ChoiceDecl
  | .path tag [] => (choiceOf? file type tag.text).filter (·.parts.isEmpty)
  | _ => none

mutual
/-- What a value uses, given the type it must have and the names in scope, each
with its type: as `Fits` reads it, a name alone is a tag when the type has a
choice of that tag, and otherwise a name in scope or a top-level value. -/
def Value.uses (file : File) (scope : ValueScope) : Value → String → List Use
  | .number .., _ => []
  | .decimal .., _ => []
  | .text .., _ => []
  | .parts fields _, type => Value.fieldUses file scope fields (file.partTypes type)
  | .tag tg fields, type =>
    .choice type tg.text :: Value.fieldUses file scope fields (file.choicePartTypes type tg.text)
  | .path head names, type =>
    if names.isEmpty && (choiceOf? file type head.text).isSome then [.choice type head.text]
    else
      let reads := match nameType file scope.values head.text with
        | none => []
        | some t =>
          match names, scope.choices.lookup head.text with
          | first :: rest, some choice =>
            match choice.parts.find? (·.name.text == first.text) with
            | some field => .part t (some choice.tag.text) first.text :: partReads file field.type.text rest
            | none => []
          | _, _ => partReads file t names
      (if (scope.values.lookup head.text).isSome then .inScope head.text else .value head.text) :: reads
  | .binary sym left right, type =>
    .op type sym.op :: (Value.uses file scope left type ++ Value.uses file scope right type)
  | .call ⟨"#typed count", _⟩ [.path type [], argument], _ =>
    .fn countName :: .type type.text :: Value.uses file scope argument ""
  | .call fn arguments, _ =>
    .fn fn.text :: Value.argUses file scope arguments (file.paramTypes fn.text)
  | .range left right _, type =>
    let item := (file.rangeItem? type).getD ""
    Value.uses file scope left item ++ Value.uses file scope right item
  | .list items _, type =>
    Value.argUses file scope items (items.map fun _ => (file.listItem? type).getD "")
  | .listAppend target item name receiver, _ =>
    .fn (if name.text == appendName then appendName else methodKey receiver name.text) ::
      (Value.uses file scope target receiver ++
      Value.uses file scope item ((file.listItem? receiver).getD ""))
  | .method target fn arguments receiver, _ =>
    .fn (methodKey receiver fn.text) :: (Value.uses file scope target receiver ++
      Value.argUses file scope arguments ((file.paramTypes (methodKey receiver fn.text)).drop 1))
  | .matchValue subject _ arms _, type =>
    let subjectUse := if (scope.values.lookup subject.text).isSome then
      Use.inScope subject.text else Use.value subject.text
    let tagUses := match nameType file scope.values subject.text with
      | some type => arms.map (fun arm => Use.handles type arm.tag.text)
      | none => []
    subjectUse :: tagUses ++ Value.armUses file scope subject type arms
  | .matchCall fn args _ _, _ =>
    .fn fn.text :: Value.argUses file scope args (file.paramTypes fn.text)
  | .forValue item collection collectionType accumulator initial body _, type =>
    let itemType := (file.iterationItem? collectionType).getD ""
    Value.uses file scope collection collectionType ++ Value.uses file scope initial type ++
      Value.branchUses file ((scope.bind item.text itemType).bind accumulator.text type) body type
  | .ifValue _ (.call fn [receiver, requested]) (.path stored []) "#map lookup" matched missing _, type =>
    let receiverType := (scope.typeOf? file receiver).getD ""
    let types := (file.typeNamed? receiverType).bind (·.mapItems)
    let keyType := (types.map (·.1.text)).getD ""
    let valueType := (types.map (·.2.text)).getD ""
    [Use.fn fn.text, Use.op keyType .equal] ++
      Value.uses file scope receiver receiverType ++ Value.uses file scope requested keyType ++
      Value.branchUses file (scope.bind stored.text valueType) matched type ++
      Value.branchUses file scope missing type
  | .ifValue _ (.call fn [receiver, requested, value]) (.path updated []) "#collection insertion" inserted present _, type =>
    let receiverType := (scope.typeOf? file receiver).getD ""
    let types := (file.typeNamed? receiverType).bind (·.mapItems)
    let keyType := (types.map (·.1.text)).getD ""
    let valueType := (types.map (·.2.text)).getD ""
    [Use.fn fn.text, Use.op keyType .equal] ++
      Value.uses file scope receiver receiverType ++ Value.uses file scope requested keyType ++
      Value.uses file scope value valueType ++
      Value.branchUses file (scope.bind updated.text receiverType) inserted type ++
      Value.branchUses file scope present type
  | .ifValue _ (.call fn [receiver, requested]) (.path updated []) "#collection insertion" inserted present _, type =>
    let receiverType := (scope.typeOf? file receiver).getD ""
    let itemType := (file.listItem? receiverType).getD ""
    [Use.fn fn.text, Use.op itemType .equal] ++
      Value.uses file scope receiver receiverType ++ Value.uses file scope requested itemType ++
      Value.branchUses file (scope.bind updated.text receiverType) inserted type ++
      Value.branchUses file scope present type
  | .ifValue _ (.call fn [.path destination [], receiver, requested]) (.path remaining []) "#list removal" yes no _, type =>
    let receiverType := (scope.typeOf? file receiver).getD ""
    let itemType := (file.listItem? receiverType).getD ""
    [Use.fn fn.text, Use.type destination.text, Use.op itemType .equal] ++
      Value.uses file scope receiver receiverType ++ Value.uses file scope requested itemType ++
      Value.branchUses file (scope.bind remaining.text destination.text) yes type ++ Value.branchUses file scope no type
  | .ifValue _ (.call fn [receiver, predicate]) (.path remaining []) "#list removal" yes no _, type =>
    let receiverType := (scope.typeOf? file receiver).getD ""
    .fn fn.text :: (Value.uses file scope receiver receiverType ++ Value.uses file scope predicate "" ++
      Value.branchUses file (scope.bind remaining.text receiverType) yes type ++ Value.branchUses file scope no type)
  | .ifValue op left right operandType yes no _, type =>
    let leftUses := match comparedChoice? file operandType left with
      | some choice => [Use.handles operandType choice.tag.text]
      | none => Value.uses file scope left operandType
    let rightUses := match comparedChoice? file operandType right with
      | some choice => [Use.handles operandType choice.tag.text]
      | none => Value.uses file scope right operandType
    Use.op operandType op.op :: (leftUses ++ rightUses ++
      Value.branchUses file scope yes type ++ Value.branchUses file scope no type)
  | .convert target value, _ => Value.uses file scope value (file.conversionOperandType target.text)
termination_by value _ => (sizeOf value, 0)

/-- A conditional branch uses names in its own block scope. -/
def Value.branchUses (file : File) (scope : ValueScope) : ConditionalBranch Value → String → List Use
  | ⟨none, value⟩, type => Value.uses file scope value type
  | ⟨some steps, value⟩, type =>
    let (uses, out) := stepsUses file scope steps
    uses ++ Value.uses file out value type
termination_by branch _ => (sizeOf branch, 0)

/-- Each arm uses its steps and result, in a scope local to that arm. -/
def Value.armUses (file : File) (scope : ValueScope) (subject : Name) (type : String) :
    List (MatchArm Value) → List Use
  | [] => []
  | ⟨armTag, none, result⟩ :: arms =>
    Value.uses file (scope.select file subject armTag) result type ++
      Value.armUses file scope subject type arms
  | ⟨armTag, some steps, result⟩ :: arms =>
    let (uses, resultScope) := stepsUses file (scope.select file subject armTag) steps
    uses ++ Value.uses file resultScope result type ++ Value.armUses file scope subject type arms
termination_by arms => (sizeOf arms, 0)

/-- What given parts use, each at the type of the part in its place. -/
def Value.fieldUses (file : File) (scope : ValueScope) :
    List (Name × Value) → List String → List Use
  | [], _ => []
  | (_, value) :: fields, type :: types =>
    Value.uses file scope value type ++ Value.fieldUses file scope fields types
  | (_, value) :: fields, [] =>
    Value.uses file scope value "" ++ Value.fieldUses file scope fields []
termination_by fields _ => (sizeOf fields, 0)

/-- What a call's values use, each at its parameter's type. -/
def Value.argUses (file : File) (scope : ValueScope) :
    List Value → List String → List Use
  | [], _ => []
  | value :: values, type :: types =>
    Value.uses file scope value type ++ Value.argUses file scope values types
  | value :: values, [] => Value.uses file scope value "" ++ Value.argUses file scope values []
termination_by arguments _ => (sizeOf arguments, 0)
/-- What giving a value to a contract uses: the value, and every part of it, since
an implementation may read any of them. -/
def printUses (file : File) (scope : ValueScope) (argument : Value) : List Use :=
  Value.uses file scope argument "" ++
    match argument with
    | .path head names =>
      match scope.follow file head names with
      | some type => shows file file.types.length type
      | none => []
    | _ => []
termination_by (sizeOf argument, 1)

def printArgsUses (file : File) (scope : ValueScope) : List Value → List Use
  | [] => []
  | argument :: arguments => printUses file scope argument ++ printArgsUses file scope arguments
termination_by arguments => (sizeOf arguments, 0)

/-- What the steps use and the scope they leave for the result. -/
def stepsUses (file : File) (scope : ValueScope) :
    List Step → List Use × ValueScope
  | [] => ([], scope)
  | .bind name type value :: steps =>
    let (uses, out) := stepsUses file (scope.bind name.text type.text) steps
    (.type type.text :: Value.uses file scope value type.text ++ uses, out)
  | .call contract operation arguments :: steps =>
    let (uses, out) := stepsUses file scope steps
    (.contractOp contract.text operation.text :: printArgsUses file scope arguments ++ uses, out)
  | .ask name type contract operation arguments :: steps =>
    let inputs := match (file.contractNamed? contract.text).bind (·.opNamed? operation.text) with
      | some op => [Use.input op.result.text]
      | none => []
    let (uses, out) := stepsUses file (if name.text == "_" then scope else scope.bind name.text type.text) steps
    (.type type.text :: .contractOp contract.text operation.text :: inputs ++
      printArgsUses file scope arguments ++ uses, out)
termination_by steps => (sizeOf steps, 0)
end

/-- What a function's steps and return value use. -/
def stepUses (file : File) (result : String) (returnValue : Value)
    (scope : List (String × String)) (steps : List Step) : List Use :=
  let (uses, out) := stepsUses file { values := scope } steps
  uses ++ Value.uses file out returnValue result

/-- A type's parts, each with the tag of its choice, if it is in one. -/
def TypeDecl.partDecls (t : TypeDecl) : List (Option String × PartDecl) :=
  match t.body with
  | .stored _ => []
  | .parts ps => ps.map fun p => (none, p)
  | .choices cs => cs.flatMap fun c => c.parts.map fun p => (some c.tag.text, p)
  | .list .. | .range .. => []

/-- The types a type is made of: its parts, list items, or map entries. -/
def TypeDecl.typeUses (t : TypeDecl) : List Use :=
  (let mapUses := match t.mapItems, t.body with
     | some (key, value), .list entry _ =>
       [Use.type key.text, Use.type value.text, Use.part entry.text none "key", Use.part entry.text none "value"]
     | _, _ => []
   (t.partDecls.map fun (_, p) => Use.type p.type.text) ++ mapUses ++
    match t.body with
    | .list item _ | .range item => [Use.type item.text]
    | body => body.predicateItem?.toList.map (fun item => .type item.text)).filter (· != .type t.name.text)

/-- A type's choices; none for a type without choices. -/
def TypeDecl.choiceDecls (t : TypeDecl) : List ChoiceDecl :=
  match t.body with
  | .choices cs => cs
  | _ => []

/-- A defined operation's parameters; none for the short form. -/
def OpDecl.params (d : OpDecl) : List Name :=
  match d.form with
  | .defined _ left right _ => [left, right]
  | .short _ => []

/-- What a defined operation's result uses, with its parameters in scope. -/
def OpDecl.bodyUses (file : File) (d : OpDecl) : List Use :=
  match d.form with
  | .defined _ left right body =>
    Value.uses file { values := [(left.text, d.type.text), (right.text, d.type.text)] } body d.type.text
  | .short _ => []

/-- The values a function declares. -/
def FnDecl.locals (f : FnDecl) : List Name :=
  f.steps.filterMap fun
    | .bind name .. => some name
    | .ask name .. => if name.text == "_" then none else some name
    | .call .. => none

/-- What a function's body uses, with its parameters in scope. -/
def FnDecl.bodyUses (file : File) (f : FnDecl) : List Use :=
  stepUses file f.result.text f.returnValue f.scope f.steps

/-- Platforms called by a function, including calls in match arms. -/
def FnDecl.calledPlatforms (f : FnDecl) (file : File) : List String :=
  (f.bodyUses file).filterMap fun
    | .contractOp platform _ => some platform
    | _ => none

/-- A function (notebook: reference/functions): a valid name (V1), no value's (F7); `main` an entry
point taking nothing (M14), returning `ExitCode` (M3); one that is no entry point taking at least
one parameter (F1) and needing nothing (F4); each parameter a valid name (V1) of a
declared type (F3), each named once (F2); its result a declared type (F3); needing
only declared contracts (M4), each once (M5) and each used (M7); and valid steps,
with a value of its result to return. -/
def ValidFn (file : File) (f : FnDecl) : Prop :=
  FnNameOK file f ∧ f.name.text ∉ file.values.map (·.name.text) ∧
    (f.name.text = "main" → f.entry = true ∧ f.params.length ≤ 1) ∧
    (f.name.text = "main" → ExitCodeType file f.result.text) ∧
    (f.entry = false → f.params ≠ []) ∧
    (∀ p ∈ f.params, ValidLowerName p.name.text ∧ (file.typeNamed? p.type.text).isSome) ∧
    (f.params.map (·.name.text)).Nodup ∧ (file.typeNamed? f.result.text).isSome ∧
    (f.entry = false → f.needs = []) ∧
    (∀ n ∈ f.needs, (file.contractNamed? n.text).isSome) ∧ (f.needs.map (·.text)).Nodup ∧
    (∀ n ∈ f.needs, n.text ∈ f.calledPlatforms file) ∧
    ValidClauses file f ∧
    ValidSteps file (f.needs.map (·.text)) f.result.text f.returnValue f.scope f.steps

/-- The values a test declares. -/
def TestDecl.locals (t : TestDecl) : List Name :=
  t.lines.filterMap fun | .bind name .. => some name | _ => none

/-- What a test's lines use, with `scope` its values so far. -/
def testUses (file : File) : List (String × String) → List TestLine → List Use
  | _, [] => []
  | scope, .bind name type value :: lines =>
    Value.uses file { values := scope } value type.text ++ testUses file ((name.text, type.text) :: scope) lines
  | scope, .run fn arguments :: lines =>
    (match file.fnNamed? fn.text with
      | some f => (arguments.zip f.params).flatMap fun (a, p) => Value.uses file { values := scope } a p.type.text
      | none => []) ++ testUses file scope lines
  | scope, .answer contract operation arguments value :: lines =>
    (match file.contractNamed? contract.text with
      | some c =>
        match c.opNamed? operation.text with
        | some o =>
          ((arguments.zip o.params).flatMap fun (a, p) => Value.uses file { values := scope } a p.type.text) ++
            Value.uses file { values := scope } value o.result.text
        | none => []
      | none => []) ++ testUses file scope lines

/-- What a test's lines use. -/
def TestDecl.bodyUses (file : File) (t : TestDecl) : List Use := testUses file [] t.lines

/-- The functions an expression in a guarantee calls. A call's values are names or
literals, so calls do not nest. -/
def claimCalls : Value → List String
  | .call fn _ => [fn.text]
  | .binary _ left right => claimCalls left ++ claimCalls right
  | _ => []

/-- The queries a promise reads: each call in it, nested in tags at most `fuel`
deep (notebook: reference/promises). -/
def promiseQueries : Nat → Value → List String
  | 0, _ => []
  | _ + 1, .call fn _ => [fn.text]
  | fuel + 1, .tag _ fields => fields.flatMap fun (_, v) => promiseQueries fuel v
  | fuel + 1, .binary _ left right => promiseQueries fuel left ++ promiseQueries fuel right
  | _ + 1, _ => []

/-- What a platform's promises use: each query a promise reads is called, by the
promise's tests, so its result comes in from the platform, and compared whole, so
every part of it is read. -/
def PlatformDecl.promiseUses (file : File) (p : PlatformDecl) : List Use :=
  p.ops.flatMap fun o => o.promises.flatMap fun pr => pr.holds.comparisons.flatMap fun (l, _, r) =>
    (promiseQueries 8 l ++ promiseQueries 8 r).flatMap fun q =>
      match p.ops.find? (·.name.text == q) with
      | some query =>
        [Use.contractOp p.name.text query.name.text, Use.type query.result.text, Use.input query.result.text] ++
          shows file file.allTypes.length query.result.text
      | none => []

/-- What one declaration uses. A type uses the types it is made of. A test's uses do not count: what only tests use is
unused. -/
def Decl.uses (file : File) : Decl → List Use
  | .type t => t.typeUses
  | .platform p =>
    p.types.flatMap (fun (_, t) => t.typeUses) ++
    p.ops.flatMap (fun o => o.params.map fun q => Use.type q.type.text) ++
    p.promiseUses file
  | .value v => .type v.type.text :: Value.uses file { values := [] } v.value v.type.text
  | .op d => .type d.type.text :: d.bodyUses file
  | .fn f =>
    .type f.result.text :: f.params.map (fun p => Use.type p.type.text) ++
      (if f.entry then Use.output f.result.text :: f.params.map (fun p => Use.input p.type.text) else []) ++
      f.needs.map (fun n => Use.contract n.text) ++ f.bodyUses file ++
      f.claims.flatMap (fun c => (c.holds.comparisons ++ (c.given.map (·.comparisons)).getD []).flatMap
        (fun (l, _, r) => (claimCalls l ++ claimCalls r).map Use.fn))
  | .test _ => []

/-- Every declared type reachable from the types pending: each type named, its parts'
types and its items' type. Follow each declared type once, including recursive types. -/
private def reachableTypes (file : File) : Nat → List String → List String → List TypeDecl
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, seen, type :: pending =>
    if seen.contains type then reachableTypes file (fuel + 1) seen pending
    else
      match file.typeNamed? type with
      | none => reachableTypes file (fuel + 1) seen pending
      | some t =>
        let children := match t.body with
          | .list item _ | .range item => [item.text]
          | _ => t.partDecls.map (fun (_, part) => part.type.text)
        t :: reachableTypes file fuel (type :: seen) (children ++ pending)
termination_by fuel _ pending => (fuel, pending.length)

/-- What the whole file uses. What crosses the boundary has its other end outside the
program: every choice inside an input can arrive (U2), and every part inside an entry
point's result is read by its caller (U3). -/
def File.uses (file : File) : List Use :=
  let uses := file.decls.flatMap (Decl.uses file)
  let reached := fun types => reachableTypes file file.allTypes.length [] types
  let inputs := reached (uses.filterMap fun
    | .input type => some type
    | _ => none)
  let outputs := reached (uses.filterMap fun
    | .output type => some type
    | _ => none)
  uses ++
    inputs.flatMap (fun t => t.choiceDecls.map fun c => Use.choice t.name.text c.tag.text) ++
    outputs.flatMap (fun t => t.partDecls.map fun (tag, part) => Use.part t.name.text tag part.name.text)

/-- A platform type must be used (U1). Output-only choices need a program
source (U2). Input-only parts need a program read (U3). -/
def PlatformTypeUsed (uses : List Use) (d : Direction) (t : TypeDecl) : Prop :=
  Use.type t.name.text ∈ uses ∧
    (∀ c ∈ t.choiceDecls, d = .out → Use.choice t.name.text c.tag.text ∈ uses) ∧
    ∀ tp ∈ t.partDecls, d = .in → Use.part t.name.text tp.1 tp.2.name.text ∈ uses

/-- U1–U9: a declaration is used by another declaration, or by `main`. A type by
its name (U1), each of its choices by a source that can supply its tag (U2), and each of its parts by being
read (U3); a value by its name (U4); each operation by `+` or `-` (U5); each value
`main` declares by a later step or its `return` (U6); and each parameter by the
result, unless it is `_` (U7); each contract by a function needing it (U8), and each
of its operations by a call (U9). Only what nothing uses is unused: what is used only
by something unused is still used. -/
def DeclUsed (file : File) (uses : List Use) : Decl → Prop
  | .type t =>
    Use.type t.name.text ∈ uses ∧
      (∀ c ∈ t.choiceDecls, Use.choice t.name.text c.tag.text ∈ uses) ∧
      ∀ tp ∈ t.partDecls, Use.part t.name.text tp.1 tp.2.name.text ∈ uses
  | .platform p =>
    (p.ops ≠ [] → Use.contract p.name.text ∈ uses) ∧
      (∀ o ∈ p.ops, Use.contractOp p.name.text o.name.text ∈ uses) ∧
      ∀ dt ∈ p.types, PlatformTypeUsed uses dt.1 dt.2
  | .value v => Use.value v.name.text ∈ uses
  | .op d =>
    (∀ o ∈ d.symbols, Use.op d.type.text o.op ∈ uses) ∧
      ∀ p ∈ d.params, p.text = "_" ∨ Use.inScope p.text ∈ d.bodyUses file
  | .fn f =>
    (f.entry = true ∨ Use.fn f.name.text ∈ uses) ∧
      (∀ p ∈ f.params, Use.inScope p.name.text ∈ f.bodyUses file) ∧
      ∀ n ∈ f.locals, Use.inScope n.text ∈ f.bodyUses file
  | .test t => ∀ n ∈ t.locals, Use.inScope n.text ∈ t.bodyUses file

/-- Every declaration in the file is used (U1–U11). -/
def AllUsed (file : File) : Prop :=
  (∀ d ∈ file.decls, DeclUsed file file.uses d) ∧ ∃ f ∈ file.fns, f.entry = true
-- #endregion used

/-- A file is valid when every type declaration is (T1–T3, T5–T8, T10, T11), every
type has a value that can be written (T9), no two types share a name (T4), every
value declaration is valid (V1, V3–V5, O4, O6, O7, O9), no two values share a name
(V2), every `op` line is valid (O1, O2, O5), no type declares an operation twice
(O3), nothing depends on itself (O8): every value and defined operation is
reached by following what it depends on only finitely often, and there is at most
one `main` (M2), which is valid (M1, M3–M12), every contract is valid (T3, V1,
C1–C5), no two contracts share a name (C1), every test is valid (V1, X2, X3), no
two tests share a name (X1), and every declaration is used (U1–U11). Names are compared
exactly, so `Celsius` and `CELSIUS` differ. -/
def Valid (file : File) : Prop :=
  (∀ t ∈ file.types, ValidTypeDecl file t) ∧
    (∀ t ∈ file.types, Writable file t.name.text) ∧
    (file.types.map (·.name.text)).Nodup ∧
    (∀ v ∈ file.values, ValidValueDecl file v) ∧
    (file.values.map (·.name.text)).Nodup ∧
    (∀ d ∈ file.ops, ValidOpDecl file d) ∧
    file.declaredOps.Nodup ∧
    (∀ n ∈ file.nodes, Acc (DependsOn file) n) ∧
    (∀ f ∈ file.fns, ValidFn file f) ∧
    file.mains.length ≤ 1 ∧
    (file.otherFns.map (·.name.text)).Nodup ∧
    (∀ p ∈ file.platforms, ValidContractDecl file p.contract) ∧
    (file.platforms.map (·.name.text)).Nodup ∧
    (∀ p ∈ file.platforms, p.items ≠ []) ∧
    (∀ t ∈ file.tests, ValidTest file t) ∧
    (file.tests.map (·.name.text)).Nodup ∧
    AllUsed file
-- #endregion valid

end Buttermilk
