import Buttermilk.Check
import Buttermilk.ForFold
import Buttermilk.LongRepresentation

/-!
# What values are

The value each declaration names (notebook: targets/typescript). Numbers are whole
numbers, `Int`, with no range yet: overflow is not handled, so `200 + 100` is 300
and `3 - 5` is -2, as TypeScript gives. `Evaluates` says what a value is;
`valid_evaluates` proves every value of a valid file is something, with its type's
shape.
-/

namespace Buttermilk

-- #region result
/-- Test exact text equality, signed integer equality and ordering, or whether two values
have the same tag, on checked operands. The checker compares a value with choices only
with a choice that has no parts, so equal tags are equal values. For lists,
equality tests whether the list is empty. -/
def Op.test : Op → Result → Result → Bool
  | .equal, .text a, .text b => a == b
  | .notEqual, .text a, .text b => a != b
  | .equal, .number a, .number b => a == b
  | .notEqual, .number a, .number b => a != b
  | .equal, .tag a _, .tag b _ => a == b
  | .equal, .list a, .list b => a.isEmpty && b.isEmpty
  | .notEqual, .tag a _, .tag b _ => a != b
  | .less, .number a, .number b => decide (a < b)
  | .lessEqual, .number a, .number b => decide (a ≤ b)
  | .greater, .number a, .number b => decide (a > b)
  | .greaterEqual, .number a, .number b => decide (a ≥ b)
  | _, _, _ => false

mutual
/-- Whether two results are the same. -/
def Result.decEq : (a b : Result) → Decidable (a = b)
  | .decimal m, .decimal n => if h : m = n then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .number m, .number n => if h : m = n then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .text s, .text t => if h : s = t then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .parts fs, .parts gs =>
    match Result.decEqFields fs gs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .tag a fs, .tag b gs =>
    if ha : a = b then
      match Result.decEqFields fs gs with
      | isTrue h => isTrue (ha ▸ h ▸ rfl)
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    else isFalse (fun e => by cases e; exact ha rfl)
  | .list as, .list bs =>
    match Result.decEqList as bs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .decimal _, .number _
  | .number _, .decimal _
  | .decimal _, .text _
  | .text _, .decimal _
  | .decimal _, .parts _
  | .parts _, .decimal _
  | .decimal _, .tag _ _
  | .tag _ _, .decimal _
  | .decimal _, .list _
  | .list _, .decimal _
  | .number _, .text _
  | .number _, .parts _
  | .number _, .tag _ _
  | .number _, .list _
  | .text _, .number _
  | .text _, .parts _
  | .text _, .tag _ _
  | .text _, .list _
  | .parts _, .number _
  | .parts _, .text _
  | .parts _, .tag _ _
  | .parts _, .list _
  | .tag _ _, .number _
  | .tag _ _, .text _
  | .tag _ _, .parts _
  | .tag _ _, .list _
  | .list _, .number _
  | .list _, .text _
  | .list _, .parts _
  | .list _, .tag _ _ => isFalse (fun e => by cases e)

/-- Whether two lists of named results are the same. -/
def Result.decEqFields : (a b : List (String × Result)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => by cases e)
  | (n, r) :: fs, (m, s) :: gs =>
    if hn : n = m then
      match Result.decEq r s, Result.decEqFields fs gs with
      | isTrue h1, isTrue h2 => isTrue (hn ▸ h1 ▸ h2 ▸ rfl)
      | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
      | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
    else isFalse (fun e => by cases e; exact hn rfl)

/-- Whether two lists of results are the same. -/
def Result.decEqList : (a b : List Result) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => by cases e)
  | r :: rs, s :: ss =>
    match Result.decEq r s, Result.decEqList rs ss with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
end

instance : DecidableEq Result := Result.decEq

/-- The result reached by following parts: `p` then `x`. -/
def Result.project : Result → List Name → Option Result
  | r, [] => some r
  | .parts fields, part :: rest
  | .tag _ fields, part :: rest =>
    match fields.lookup part.text with
    | some r => r.project rest
    | none => none
  | .list items, part :: rest =>
    if isCountPart part.text then (Result.number items.length).project rest
    else if part.text == "first" then
      match items.head? with
      | some r => r.project rest
      | none => none
    else none
  | _, _ :: _ => none
-- #endregion result

-- #region shape
/-- Only integer storage admits a stored number. It meets its declared range and, for long, fits its signed word. -/
def storedNumberAdmitted (t : TypeDecl) (rep : Name) (n : Int) : Bool :=
  (rep.text == "int" || rep.text == "long") && t.admits n &&
    (rep.text != "long" || decide (InSignedLong n))

theorem storedNumberAdmitted_declared {t : TypeDecl} {rep : Name} {n : Int}
    (admitted : storedNumberAdmitted t rep n = true) : t.admits n = true := by
  simp only [storedNumberAdmitted, Bool.and_eq_true] at admitted
  exact admitted.1.2

private theorem literal_storedNumberAdmitted {t : TypeDecl} {rep : Name} {n : Int}
    (lo : integerMin rep.text ≤ n) (hi : n ≤ integerMax rep.text)
    (declared : t.admits n = true) (numeric : rep.text = "int" ∨ rep.text = "long") :
    storedNumberAdmitted t rep n = true := by
  by_cases wide : rep.text = "long"
  · have fits : InSignedLong n :=
      ⟨by simpa [integerMin, wide] using lo, by simpa [integerMax, wide] using hi⟩
    simp [storedNumberAdmitted, declared, wide, fits]
  · have narrow := numeric.resolve_right wide
    simp [storedNumberAdmitted, declared, narrow]

/-- If the result accepts both ends of the list's possible lengths, it accepts each length between them. -/
private theorem countFits_admitted {result : TypeDecl} {lower upper n : Int}
    (fits : result.countFits lower upper = true) (lo : lower ≤ n) (hi : n < upper) :
    ∃ rep, result.body = .stored rep ∧ storedNumberAdmitted result rep n = true := by
  cases body : result.body <;> simp [TypeDecl.countFits, body] at fits
  rename_i rep
  obtain ⟨⟨⟨⟨numeric, low⟩, high⟩, left⟩, right⟩ := fits
  refine ⟨rep, rfl, literal_storedNumberAdmitted (by omega) (by omega) ?_ numeric⟩
  cases bounds : result.limits with
  | none => simp [TypeDecl.admits, bounds]
  | some ends =>
    obtain ⟨first, last⟩ := ends
    simp only [TypeDecl.admits, bounds, Bool.and_eq_true, decide_eq_true_eq] at left right ⊢
    omega

mutual
/-- A result has a type's shape: a number for an integer-backed type; the
type's parts, in order, for a type with parts; one of its tags, with that choice's
parts, for a type with choices. A stored long also fits its signed word. A list
has the declared item shapes and meets its length restrictions. -/
inductive HasShape (file : File) : Result → String → Prop where
  | number {n : Int} {name : String} {t : TypeDecl} {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation → storedNumberAdmitted t representation n = true →
      HasShape file (.number n) name
  | decimal {bits : UInt64} {name : String} {t : TypeDecl} {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation →
      representation.text = "double" → HasShape file (.decimal bits) name
  | text {s : String} {name : String} {t : TypeDecl} {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation →
      representation.text = "string" → HasShape file (.text s) name
  | parts {fields : List (String × Result)} {name : String} {t : TypeDecl}
      {ps : List PartDecl} :
      file.typeNamed? name = some t → t.body = .parts ps → ShapeParts file fields ps →
      HasShape file (.parts fields) name
  | tag {tag : String} {fields : List (String × Result)} {name : String} {t : TypeDecl}
      {choices : List ChoiceDecl} {choice : ChoiceDecl} :
      file.typeNamed? name = some t → t.body = .choices choices →
      choices.find? (·.tag.text == tag) = some choice → ShapeParts file fields choice.parts →
      HasShape file (.tag tag fields) name
  | range {a b : Int} {name : String} {item : String} :
      file.rangeItem? name = some item → a ≤ b → HasShape file (.number a) item →
      HasShape file (.number b) item → HasShape file (rangeResult a b) name
  | list {items : List Result} {name : String} {t : TypeDecl} {item : Name} {nonEmpty : Bool} :
      file.typeNamed? name = some t → t.body = .list item nonEmpty →
      (nonEmpty = true → items ≠ []) → t.admits items.length = true → ShapeItems file items item.text →
      HasShape file (.list items) name

/-- A list's items, each with the item type's shape. -/
inductive ShapeItems (file : File) : List Result → String → Prop where
  | nil {type : String} : ShapeItems file [] type
  | cons {r : Result} {rs : List Result} {type : String} :
      HasShape file r type → ShapeItems file rs type → ShapeItems file (r :: rs) type

/-- Parts that are the parts declared, in order, each with its type's shape. -/
inductive ShapeParts (file : File) : List (String × Result) → List PartDecl → Prop where
  | nil : ShapeParts file [] []
  | cons {name : String} {r : Result} {fields : List (String × Result)} {part : PartDecl}
      {ps : List PartDecl} :
      name = part.name.text → HasShape file r part.type.text → ShapeParts file fields ps →
      ShapeParts file ((name, r) :: fields) (part :: ps)
end

theorem ShapeItems.appendItem {file : File} {type : String} {last : Result}
    (lastShape : HasShape file last type) :
    ∀ {items}, ShapeItems file items type → ShapeItems file (Buttermilk.appendItem items last) type
  | _, .nil => .cons lastShape .nil
  | _, .cons first rest => .cons first (appendItem lastShape rest)

private theorem append_preserves_shape {file : File} {type itemType : String} {r last : Result}
    (endpoint : file.listItem? type = some itemType) (unbounded : file.unboundedLength type = true)
    (target : HasShape file r type)
    (item : HasShape file last itemType) :
    ∃ items, r = .list items ∧ HasShape file (.list (appendItem items last)) type := by
  obtain ⟨⟨name, body, constraint, unordered, mapItems⟩, declared, nonEmpty, named, declaredBody, same⟩ := File.listItem_some endpoint
  simp only at declaredBody
  subst body
  cases target with
  | number found body _ => rw [named] at found; cases found; cases body
  | decimal found body _ => rw [named] at found; cases found; cases body
  | text found body _ => rw [named] at found; cases found; cases body
  | parts found body _ => rw [named] at found; cases found; cases body
  | tag found body _ _ => rw [named] at found; cases found; cases body
  | range found _ _ _ => simp [File.rangeItem?, named] at found
  | list found body _ _ shapes =>
    rw [named] at found
    cases found
    cases body
    have limits : constraint = none := by
      simpa [File.unboundedLength, named] using unbounded
    exact ⟨_, rfl, .list named rfl (fun _ => appendItem_nonempty _ _)
      (by simp [TypeDecl.admits, limits]) (shapes.appendItem (same ▸ item))⟩

-- #endregion shape

-- #region evaluates
mutual
/-- Whether a result is in its type's range: a number of a type with a range is in
it, and a record's parts are each in their own types' ranges, as the boundary checks
them (notebook: reference/types); anything else is. -/
def admitsResult (file : File) (type : String) (r : Result) : Bool :=
  match file.typeNamed? type with
  | some t =>
    match t.body, r with
    | .stored rep, .number n => storedNumberAdmitted t rep n
    | .stored rep, .decimal _ => rep.text == "double"
    | .stored rep, _ => rep.text != "long" && rep.text != "int" && (rep.text == "string" || t.limits.isNone)
    | .parts ps, .parts fields => admitsParts file ps fields
    | .parts _, _ => false
    | _, _ => true
  | none => true
termination_by sizeOf r

/-- A record's parts are its type's parts, in order, each in its type's range. -/
def admitsParts (file : File) : List PartDecl → List (String × Result) → Bool
  | [], [] => true
  | p :: ps, (n, r) :: rest => n == p.name.text && admitsResult file p.type.text r && admitsParts file ps rest
  | _, _ => false
termination_by _ fields => sizeOf fields
end

/-- Conversion preserves the input value and checks the destination's restriction. -/
def TypeDecl.conversionAdmits (t : TypeDecl) (r : Result) : Bool :=
  match t.body, r with
  | .stored _, .number n => t.admits n
  | .list _ true, .list items => !items.isEmpty && t.admits items.length
  | _, _ => false

/-- A function's parameters bound to the values a call gives, in order. -/
def bindParams : List ParamDecl → List Result → List (String × Result)
  | p :: ps, r :: rs => (p.name.text, r) :: bindParams ps rs
  | _, _ => []

mutual
/-- `SourceEvaluates file withMatch env v type r`: the value `v`, written where a `type` is
expected, with the parameters in `env`, is `r`. A number is its digits. Parts and a
tag are their parts' results. A name alone that is a tag is that tag. A name is its
parameter's result, or its top-level value's, and a path follows parts from there.
A sum or difference of a type stored as a primitive adds or subtracts; of a type
with parts, it is the result of the type's defined operation. -/
inductive SourceEvaluates (file : File) (withMatch : Bool) : List (String × Result) → Value → String → Result → Prop where
  | number {env : List (String × Result)} {text : String} {position : Position} {type : String} :
      SourceEvaluates file withMatch env (.number text position) type (.number text.toInt!)
  | decimal {env : List (String × Result)} {s : String} {position : Position} {type : String} :
      SourceEvaluates file withMatch env (.decimal s position) type (.decimal (decimalBits s))
  | text {env : List (String × Result)} {s : String} {position : Position} {type : String} :
      SourceEvaluates file withMatch env (.text s position) type (.text s)
  | parts {env : List (String × Result)} {fields : List (Name × Value)} {position : Position}
      {type : String} {results : List (String × Result)} :
      SourceEvaluatesFields file withMatch env fields (file.partTypes type) results →
      SourceEvaluates file withMatch env (.parts fields position) type (.parts results)
  | tag {env : List (String × Result)} {tag : Name} {fields : List (Name × Value)} {type : String}
      {results : List (String × Result)} :
      SourceEvaluatesFields file withMatch env fields (file.choicePartTypes type tag.text) results →
      SourceEvaluates file withMatch env (.tag tag fields) type (.tag tag.text results)
  | tagAlone {env : List (String × Result)} {tag : Name} {type : String} {choice : ChoiceDecl} :
      choiceOf? file type tag.text = some choice →
      SourceEvaluates file withMatch env (.path tag []) type (.tag tag.text [])
  | param {env : List (String × Result)} {head : Name} {parts : List Name} {type : String}
      {r result : Result} :
      (parts = [] → choiceOf? file type head.text = none) →
      env.lookup head.text = some r → r.project parts = some result → admitsResult file type result = true →
      SourceEvaluates file withMatch env (.path head parts) type result
  | value {env : List (String × Result)} {head : Name} {parts : List Name} {type : String}
      {v : ValueDecl} {r result : Result} :
      (parts = [] → choiceOf? file type head.text = none) →
      env.lookup head.text = none → file.values.find? (·.name.text == head.text) = some v →
      SourceEvaluates file withMatch [] v.value v.type.text r → r.project parts = some result →
      admitsResult file type result = true →
      SourceEvaluates file withMatch env (.path head parts) type result
  | primitive {env : List (String × Result)} {op : OpSym} {left right : Value} {type : String}
      {t : TypeDecl} {representation : Name} {a b : Int} :
      file.typeNamed? type = some t → t.body = .stored representation →
      SourceEvaluates file withMatch env left type (.number a) → SourceEvaluates file withMatch env right type (.number b) →
      op.op.canEvaluate b = true →
      SourceEvaluates file withMatch env (.binary op left right) type
        (.number (op.op.arithmetic (file.isLong type) a b))
  | defined {env : List (String × Result)} {op : OpSym} {left right : Value} {type : String}
      {p q : Name} {body : Value} {a b result : Result} :
      file.definedOp? type op.op = some (p, q, body) →
      SourceEvaluates file withMatch env left type a → SourceEvaluates file withMatch env right type b →
      SourceEvaluates file withMatch [(p.text, a), (q.text, b)] body type result →
      SourceEvaluates file withMatch env (.binary op left right) type result
  | range {env : List (String × Result)} {start upper : Value} {type item : String}
      {a b : Int} {position : Position} :
      file.rangeItem? type = some item → a ≤ b →
      SourceEvaluates file withMatch env start item (.number a) →
      SourceEvaluates file withMatch env upper item (.number b) →
      SourceEvaluates file withMatch env (.range start upper position) type (rangeResult a b)
  | list {env : List (String × Result)} {items : List Value} {position : Position} {type : String}
      {rs : List Result} :
      SourceEvaluatesItems file withMatch env items ((file.listItem? type).getD "") rs →
      SourceEvaluates file withMatch env (.list items position) type (.list rs)
  | call {env : List (String × Result)} {fn : Name} {arguments : List Value} {type : String}
      {f : FnDecl} {rs : List Result} {r : Result} :
      file.fnNamed? fn.text = some f →
      SourceEvaluatesArgs file withMatch env arguments (f.params.map (·.type.text)) rs →
      SourceEvaluatesBody file withMatch (bindParams f.params rs) f.steps f.returnValue f.result.text r →
      SourceEvaluates file withMatch env (.call fn arguments) type r
  | listAppend {env : List (String × Result)} {target item : Value} {name : Name}
      {type receiver itemType : String} {items : List Result} {last : Result} :
      file.listItem? receiver = some itemType →
      SourceEvaluates file withMatch env target receiver (.list items) →
      SourceEvaluates file withMatch env item itemType last →
      file.appendLengthAdmitted receiver items.length = true →
      SourceEvaluates file withMatch env (.listAppend target item name receiver) type (.list (appendItem items last))
  | method {env : List (String × Result)} {target : Value} {fn : Name} {arguments : List Value}
      {receiver type : String} {f : FnDecl} {a : Result} {rs : List Result} {r : Result} :
      file.fnNamed? (methodKey receiver fn.text) = some f → f.params ≠ [] →
      SourceEvaluates file withMatch env target receiver a →
      SourceEvaluatesArgs file withMatch env arguments ((f.params.drop 1).map (·.type.text)) rs →
      SourceEvaluatesBody file withMatch (bindParams f.params (a :: rs)) f.steps f.returnValue f.result.text r →
      SourceEvaluates file withMatch env (.method target fn arguments receiver) type r

  | matchLocal {env : List (String × Result)} {subject : Name} {arms : List (MatchArm Value)}
      {position : Position} {type tag : String} {fields : List (String × Result)} {arm : MatchArm Value}
      {r : Result} :
      withMatch = true →
      env.lookup subject.text = some (.tag tag fields) →
      arms.find? (fun a => a.tag.text == tag) = some arm →
      SourceEvaluatesBody file withMatch env (arm.steps.getD []) arm.result type r →
      SourceEvaluates file withMatch env (.matchValue subject [] arms position) type r
  | matchGlobal {env : List (String × Result)} {subject : Name} {arms : List (MatchArm Value)}
      {position : Position} {type tag : String} {fields : List (String × Result)} {arm : MatchArm Value}
      {decl : ValueDecl} {r : Result} :
      withMatch = true →
      env.lookup subject.text = none →
      file.values.find? (·.name.text == subject.text) = some decl →
      SourceEvaluates file withMatch [] decl.value decl.type.text (.tag tag fields) →
      arms.find? (fun a => a.tag.text == tag) = some arm →
      SourceEvaluatesBody file withMatch env (arm.steps.getD []) arm.result type r →
      SourceEvaluates file withMatch env (.matchValue subject [] arms position) type r

  | ifValue {env : List (String × Result)} {op : OpSym} {left right : Value}
      {operandType type : String} {a b : Result} {yes no : ConditionalBranch Value} {position : Position} {r : Result} :
      withMatch = true →
      SourceEvaluates file withMatch env left operandType a →
      SourceEvaluates file withMatch env right operandType b →
      (let branch := if op.op.test a b then yes else no
       SourceEvaluatesBody file withMatch env (branch.steps.getD []) branch.result type r) →
      SourceEvaluates file withMatch env (.ifValue op left right operandType yes no position) type r
  /-- A fold: its collection's items in order, each turn starting with the value the
  last one gave. -/
  | forValue {env : List (String × Result)} {item accumulator : Name} {collection initial : Value}
      {collectionType type : String} {body : ConditionalBranch Value} {position : Position}
      {values state r : Result} {cursor : ForCursor} :
      withMatch = true →
      SourceEvaluates file withMatch env collection collectionType values →
      ForCursor.ofResult values = some cursor →
      SourceEvaluates file withMatch env initial type state →
      SourceEvaluatesFor file withMatch env item.text accumulator.text body type cursor state r →
      SourceEvaluates file withMatch env
        (.forValue item collection collectionType accumulator initial body position) type r
  /-- Arithmetic inside a conversion, on the primitive itself: `int` or `long`, which
  no declared type is named (notebook: reference/conversions). -/
  | unwrapped {env : List (String × Result)} {op : OpSym} {left right : Value} {type : String} {a b : Int} :
      withMatch = true → (type == "int" || type == "long") = true → file.typeNamed? type = none →
      file.definedOp? type op.op = none →
      SourceEvaluates file withMatch env left type (.number a) → SourceEvaluates file withMatch env right type (.number b) →
      op.op.canEvaluate b = true →
      SourceEvaluates file withMatch env (.binary op left right) type
        (.number (op.op.arithmetic (file.isLong type) a b))
  /-- A conversion returns the input value when the destination admits it. -/
  | convert {env : List (String × Result)} {target : Name} {value : Value} {type : String}
      {t : TypeDecl} {r : Result} :
      withMatch = true → file.typeNamed? target.text = some t →
      SourceEvaluates file withMatch env value t.conversionOperandType r → t.conversionAdmits r = true →
      SourceEvaluates file withMatch env (.convert target value) type r

/-- Given parts, each evaluated at the type of the part in its place. -/
inductive SourceEvaluatesFields (file : File) (withMatch : Bool) : List (String × Result) → List (Name × Value) → List String → List (String × Result) → Prop where
  | nil {env : List (String × Result)} {types : List String} :
      SourceEvaluatesFields file withMatch env [] types []
  | cons {env : List (String × Result)} {name : Name} {value : Value}
      {fields : List (Name × Value)} {type : String} {types : List String} {r : Result}
      {results : List (String × Result)} :
      SourceEvaluates file withMatch env value type r → SourceEvaluatesFields file withMatch env fields types results →
      SourceEvaluatesFields file withMatch env ((name, value) :: fields) (type :: types) ((name.text, r) :: results)

/-- A call's values, each evaluated at its parameter's type. -/
inductive SourceEvaluatesArgs (file : File) (withMatch : Bool) : List (String × Result) → List Value → List String → List Result → Prop where
  | nil {env : List (String × Result)} : SourceEvaluatesArgs file withMatch env [] [] []
  | cons {env : List (String × Result)} {value : Value} {values : List Value} {type : String}
      {types : List String} {r : Result} {rs : List Result} :
      SourceEvaluates file withMatch env value type r → SourceEvaluatesArgs file withMatch env values types rs →
      SourceEvaluatesArgs file withMatch env (value :: values) (type :: types) (r :: rs)

/-- A list's items, each at the item type. -/
inductive SourceEvaluatesItems (file : File) (withMatch : Bool) : List (String × Result) → List Value → String → List Result → Prop where
  | nil {env : List (String × Result)} {type : String} : SourceEvaluatesItems file withMatch env [] type []
  | cons {env : List (String × Result)} {v : Value} {vs : List Value} {type : String} {r : Result}
      {rs : List Result} :
      SourceEvaluates file withMatch env v type r → SourceEvaluatesItems file withMatch env vs type rs →
      SourceEvaluatesItems file withMatch env (v :: vs) type (r :: rs)

/-- A function's body: each value it declares, in order, then what it returns. -/
inductive SourceEvaluatesBody (file : File) (withMatch : Bool) : List (String × Result) → List Step → Value → String → Result → Prop where
  | ret {env : List (String × Result)} {returnValue : Value} {type : String} {r : Result} :
      SourceEvaluates file withMatch env returnValue type r → SourceEvaluatesBody file withMatch env [] returnValue type r
  | bind {env : List (String × Result)} {name t : Name} {value : Value} {steps : List Step}
      {returnValue : Value} {type : String} {a r : Result} :
      SourceEvaluates file withMatch env value t.text a →
      SourceEvaluatesBody file withMatch ((name.text, a) :: env) steps returnValue type r →
      SourceEvaluatesBody file withMatch env (.bind name t value :: steps) returnValue type r

/-- A fold's turns, from where its collection is and the value so far. -/
inductive SourceEvaluatesFor (file : File) (withMatch : Bool) : List (String × Result) → String → String →
    ConditionalBranch Value → String → ForCursor → Result → Result → Prop where
  | done {env : List (String × Result)} {item accumulator : String} {body : ConditionalBranch Value}
      {type : String} {cursor : ForCursor} {state : Result} :
      cursor.advance = none → SourceEvaluatesFor file withMatch env item accumulator body type cursor state state
  | next {env : List (String × Result)} {item accumulator : String} {body : ConditionalBranch Value}
      {type : String} {cursor rest : ForCursor} {value state nextState r : Result} :
      cursor.advance = some (value, rest) →
      SourceEvaluatesBody file withMatch ((accumulator, state) :: (item, value) :: env)
        (body.steps.getD []) body.result type nextState →
      SourceEvaluatesFor file withMatch env item accumulator body type rest nextState r →
      SourceEvaluatesFor file withMatch env item accumulator body type cursor state r
end

/-- What holds of a fold's start, and of each turn's result when it held of the turn's
start, holds of the fold's result, for any number of turns. -/
theorem SourceEvaluatesFor.keeps {file : File} {withMatch : Bool} {env : List (String × Result)}
    {item accumulator type : String} {body : ConditionalBranch Value} {holds : Result → Prop}
    (turn : ∀ {value state next}, holds state →
      SourceEvaluatesBody file withMatch ((accumulator, state) :: (item, value) :: env)
        (body.steps.getD []) body.result type next → holds next)
    {cursor : ForCursor} {state r : Result}
    (run : SourceEvaluatesFor file withMatch env item accumulator body type cursor state r)
    (start : holds state) : holds r := by
  suffices ∀ limit, cursor.remaining ≤ limit → holds r from this _ (Nat.le_refl _)
  intro limit fits
  induction limit generalizing cursor state with
  | zero =>
    cases run with
    | done _ => exact start
    | next advanced _ _ => have smaller := ForCursor.advance_decreases advanced; omega
  | succ limit ih =>
    cases run with
    | done _ => exact start
    | next advanced first more =>
      have smaller := ForCursor.advance_decreases advanced
      exact ih more (turn start first) (by omega)

/-- The match-free fragment used by the original lowering theorem. -/
abbrev Evaluates (file : File) := SourceEvaluates file false
abbrev EvaluatesBody (file : File) := SourceEvaluatesBody file false
abbrev EvaluatesItems (file : File) := SourceEvaluatesItems file false
abbrev EvaluatesArgs (file : File) := SourceEvaluatesArgs file false
abbrev EvaluatesFields (file : File) := SourceEvaluatesFields file false
-- #endregion evaluates

-- #region evaluate
mutual
/-- What a value is, worked out with at most `fuel` steps of depth. -/
def evalSourceValue (file : File) (withMatch : Bool) : Nat → List (String × Result) → Value → String → Option Result
  | 0, _, _, _ => none
  | _ + 1, _, .number text _, _ => some (.number text.toInt!)
  | _ + 1, _, .decimal s _, _ => some (.decimal (decimalBits s))
  | _ + 1, _, .text s _, _ => some (.text s)
  | fuel + 1, env, .parts fields _, type =>
    (evalSourceFields file withMatch fuel env fields (file.partTypes type)).map .parts
  | fuel + 1, env, .tag tg fields, type =>
    (evalSourceFields file withMatch fuel env fields (file.choicePartTypes type tg.text)).map (.tag tg.text)
  | fuel + 1, env, .path head names, type =>
    if names.isEmpty && (choiceOf? file type head.text).isSome then some (.tag head.text [])
    else
      -- A name read at a type with a range holds a value in it.
      let inRange := fun (r : Result) => if admitsResult file type r then some r else none
      match env.lookup head.text with
      | some r => (r.project names).bind inRange
      | none =>
        match file.values.find? (·.name.text == head.text) with
        | some w => ((evalSourceValue file withMatch fuel [] w.value w.type.text).bind (·.project names)).bind inRange
        | none => none
  | fuel + 1, env, .binary sym left right, type => do
    let a ← evalSourceValue file withMatch fuel env left type
    let b ← evalSourceValue file withMatch fuel env right type
    match file.typeNamed? type, a, b with
    | some { body := .stored _, .. }, .number x, .number y =>
      if sym.op.canEvaluate y then some (.number (sym.op.arithmetic (file.isLong type) x y)) else none
    | some { body := .stored _, .. }, _, _ => none
    | _, _, _ =>
      match file.definedOp? type sym.op with
      | some (p, q, body) => evalSourceValue file withMatch fuel [(p.text, a), (q.text, b)] body type
      | none =>
        match a, b with
        | .number x, .number y =>
          if withMatch && (type == "int" || type == "long") && (file.typeNamed? type).isNone &&
              sym.op.canEvaluate y then
            some (.number (sym.op.arithmetic (file.isLong type) x y))
          else none
        | _, _ => none
  | fuel + 1, env, .convert target value, _ =>
    if withMatch then do
      let t ← file.typeNamed? target.text
      let r ← evalSourceValue file withMatch fuel env value t.conversionOperandType
      if t.conversionAdmits r then some r else none
    else none
  | fuel + 1, env, .range start upper _, type => do
    let item ← file.rangeItem? type
    let .number a ← evalSourceValue file withMatch fuel env start item | none
    let .number b ← evalSourceValue file withMatch fuel env upper item | none
    if a ≤ b then some (rangeResult a b) else none
  | fuel + 1, env, .list items _, type =>
    (evalSourceItems file withMatch fuel env items ((file.listItem? type).getD "")).map .list
  | fuel + 1, env, .call fn arguments, _ =>
    match file.fnNamed? fn.text with
    | some f =>
      match evalSourceArgs file withMatch fuel env arguments (f.params.map (·.type.text)) with
      | some rs => evalSourceBody file withMatch fuel (bindParams f.params rs) f.steps f.returnValue f.result.text
      | none => none
    | none => none
  | fuel + 1, env, .listAppend target item _ receiver, _ => do
    let itemType ← file.listItem? receiver
    let .list items ← evalSourceValue file withMatch fuel env target receiver | none
    let last ← evalSourceValue file withMatch fuel env item itemType
    if file.appendLengthAdmitted receiver items.length then some (.list (appendItem items last)) else none
  | fuel + 1, env, .method target fn arguments receiver, _ =>
    match file.fnNamed? (methodKey receiver fn.text) with
    | some f =>
      if f.params.isEmpty then none else do
        let a ← evalSourceValue file withMatch fuel env target receiver
        let rs ← evalSourceArgs file withMatch fuel env arguments ((f.params.drop 1).map (·.type.text))
        evalSourceBody file withMatch fuel (bindParams f.params (a :: rs)) f.steps f.returnValue f.result.text
    | none => none
  | fuel + 1, env, .forValue item collection collectionType acc initial body _, type =>
    if withMatch then do
      let values ← evalSourceValue file withMatch fuel env collection collectionType
      let cursor ← ForCursor.ofResult values
      let start ← evalSourceValue file withMatch fuel env initial type
      evalSourceFold file withMatch fuel env item.text acc.text body type cursor start
    else none
  | fuel + 1, env, .ifValue op left right operandType yes no _, type =>
    if withMatch then do
      let a ← evalSourceValue file withMatch fuel env left operandType
      let b ← evalSourceValue file withMatch fuel env right operandType
      let branch := if op.op.test a b then yes else no
      evalSourceBody file withMatch fuel env (branch.steps.getD []) branch.result type
    else none
  | _ + 1, _, .matchValue _ (_ :: _) _ _, _ | _ + 1, _, .matchCall .., _ => none
  | fuel + 1, env, .matchValue subject [] arms _, type =>
    if withMatch then
      let value : Option Result := match env.lookup subject.text with
        | some value => some value
        | none => (file.values.find? (·.name.text == subject.text)).bind fun (decl : ValueDecl) =>
          evalSourceValue file withMatch fuel [] decl.value decl.type.text
      match value with
      | some (.tag tag _) =>
        (arms.find? (fun arm => arm.tag.text == tag)).bind fun (arm : MatchArm Value) =>
          evalSourceBody file withMatch fuel env (arm.steps.getD []) arm.result type
      | _ => none
    else none
termination_by fuel => (fuel, 0, 0)

/-- What given parts are, each at the type of the part in its place. -/
def evalSourceFields (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result)) :
    List (Name × Value) → List String → Option (List (String × Result))
  | [], _ => some []
  | (name, value) :: fields, type :: types => do
    let r ← evalSourceValue file withMatch fuel env value type
    let rs ← evalSourceFields file withMatch fuel env fields types
    some ((name.text, r) :: rs)
  | _ :: _, [] => none
termination_by fields => (fuel, 1, fields.length)

/-- What a call's values are, each at its parameter's type. -/
def evalSourceArgs (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result)) :
    List Value → List String → Option (List Result)
  | [], [] => some []
  | [], _ :: _ => none
  | value :: values, type :: types => do
    let r ← evalSourceValue file withMatch fuel env value type
    let rs ← evalSourceArgs file withMatch fuel env values types
    some (r :: rs)
  | _ :: _, [] => none
termination_by values => (fuel, 1, values.length)

/-- What a list's items are, each at the item type. -/
def evalSourceItems (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result)) :
    List Value → String → Option (List Result)
  | [], _ => some []
  | v :: vs, type => do
    let r ← evalSourceValue file withMatch fuel env v type
    let rs ← evalSourceItems file withMatch fuel env vs type
    some (r :: rs)
termination_by vs => (fuel, 1, vs.length)

/-- What a function's body gives: its values in order, then what it returns. -/
def evalSourceBody (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result)) :
    List Step → Value → String → Option Result
  | [], returnValue, type => evalSourceValue file withMatch fuel env returnValue type
  | .bind name t value :: steps, returnValue, type =>
    match evalSourceValue file withMatch fuel env value t.text with
    | some a => evalSourceBody file withMatch fuel ((name.text, a) :: env) steps returnValue type
    | none => none
  | .call .. :: _, _, _ => none
  | .ask .. :: _, _, _ => none
termination_by steps => (fuel, 2, steps.length)

/-- Run each turn at the same depth, advancing the cursor after a successful turn. -/
def evalSourceFold (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result))
    (item acc : String) (body : ConditionalBranch Value) (type : String)
    (cursor : ForCursor) (state : Result) : Option Result :=
  match h : cursor.advance with
  | none => some state
  | some (value, rest) => do
    let next ← evalSourceBody file withMatch fuel ((acc, state) :: (item, value) :: env)
      (body.steps.getD []) body.result type
    evalSourceFold file withMatch fuel env item acc body type rest next
termination_by (fuel, 3, cursor.remaining)
decreasing_by
  · simp_wf
    exact .right _ (.left _ _ (by decide))
  · simp_wf
    exact .right _ (.right _ (ForCursor.advance_decreases (by assumption)))
end

abbrev evalValue (file : File) := evalSourceValue file false
abbrev evalFields (file : File) := evalSourceFields file false
abbrev evalArgs (file : File) := evalSourceArgs file false
abbrev evalItems (file : File) := evalSourceItems file false
abbrev evalBody (file : File) := evalSourceBody file false

/-- The steps of depth the evaluator is given. -/
def evalFuel : Nat := 10000

/-- Each top-level value's name and what it is, in the order the file declares them. -/
def evaluate (file : File) : List (String × Option Result) :=
  file.values.map fun v => (v.name.text, evalValue file evalFuel [] v.value v.type.text)

/-- Text as a literal writes it: a quote, a backslash, a line break and a tab escaped. -/
def escapeText (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '\n' then "\\n"
    else if c = '\t' then "\\t" else c.toString)

mutual
/-- A result written as a Buttermilk value: `3`, `(x = 3, y = 7)`, `circle(radius = 5)`. -/
def Result.show : Result → String
  | .decimal bits => "double(\"" ++ toString bits ++ "\")"
  | .number n => toString n
  | .text s => "\"" ++ escapeText s ++ "\""
  | .parts fields => "(" ++ Result.showFields fields ++ ")"
  | .tag name [] => name
  | .tag name fields => name ++ "(" ++ Result.showFields fields ++ ")"
  | .list items => "[" ++ Result.showItems items ++ "]"

/-- Parts written as `x = 3, y = 7`. -/
def Result.showFields : List (String × Result) → String
  | [] => ""
  | [(name, r)] => name ++ " = " ++ r.show
  | (name, r) :: fields => name ++ " = " ++ r.show ++ ", " ++ Result.showFields fields

/-- A list's items written as `"Ada", "Bo"`. -/
def Result.showItems : List Result → String
  | [] => ""
  | [r] => r.show
  | r :: rs => r.show ++ ", " ++ Result.showItems rs
end

/-- The lines a program prints: each value, `name = value`, in the file's order. -/
def evaluateLines (file : File) : List String :=
  (evaluate file).map fun (name, r) => s!"{name} = {(r.map Result.show).getD "?"}"

/-- The text a program prints: each value on its own line. -/
def evaluateText (file : File) : String :=
  "".intercalate ((evaluateLines file).map (· ++ "\n"))
-- #endregion evaluate

mutual
/-- What the evaluator gives a value is what the value is. -/
theorem evalSourceValue_sound (file : File) (withMatch : Bool) : ∀ (fuel : Nat) (env : List (String × Result)) (v : Value)
    (type : String) (r : Result), evalSourceValue file withMatch fuel env v type = some r →
    SourceEvaluates file withMatch env v type r
  | 0, _, _, _, _, h => by simp [evalSourceValue] at h
  | _ + 1, _, .number _ _, _, r, h => by
    simp only [evalSourceValue, Option.some.injEq] at h; subst h; exact .number
  | _ + 1, _, .decimal _ _, _, r, h => by
    simp only [evalSourceValue, Option.some.injEq] at h; subst h; exact .decimal
  | _ + 1, _, .text _ _, _, r, h => by
    simp only [evalSourceValue, Option.some.injEq] at h; subst h; exact .text
  | fuel + 1, env, .parts fields _, type, r, h => by
    simp only [evalSourceValue, Option.map_eq_some_iff] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    exact .parts (evalSourceFields_sound file withMatch fuel env fields _ rs hrs)
  | fuel + 1, env, .tag tg fields, type, r, h => by
    simp only [evalSourceValue, Option.map_eq_some_iff] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    exact .tag (evalSourceFields_sound file withMatch fuel env fields _ rs hrs)
  | fuel + 1, env, .path head names, type, r, h => by
    simp only [evalSourceValue] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists] at hc
      obtain ⟨rfl, c, hc⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      exact .tagAlone hc
    · rename_i hc
      have hcond : names = [] → choiceOf? file type head.text = none := by
        intro hn; subst hn
        cases hco : choiceOf? file type head.text with
        | none => rfl
        | some _ => simp [hco] at hc
      split at h
      · rename_i r' hl
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, h⟩ := h
        split at h
        · rename_i hadm
          cases h
          exact .param hcond hl hx hadm
        · cases h
      · rename_i hl
        split at h
        · rename_i w hw
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨x, ⟨rw, hrw, hp⟩, h⟩ := h
          split at h
          · rename_i hadm
            cases h
            exact .value hcond hl hw (evalSourceValue_sound file withMatch fuel [] w.value w.type.text rw hrw) hp hadm
          · cases h
        · cases h
  | fuel + 1, env, .binary sym left right, type, r, h => by
    simp only [evalSourceValue, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have hea := evalSourceValue_sound file withMatch fuel env left type a ha
    have heb := evalSourceValue_sound file withMatch fuel env right type b hb
    split at h
    · rename_i t rep lim unordered mapItems x y ht
      split at h
      · rename_i allowed
        simp only [Option.some.injEq] at h; subst h
        exact .primitive (t := { name := t, body := .stored rep, limits := lim, isSet := unordered, mapItems }) ht rfl hea heb allowed
      · cases h
    · cases h
    · split at h
      · rename_i p q body hdef
        exact .defined hdef hea heb (evalSourceValue_sound file withMatch fuel _ body type r h)
      · rename_i hnodef
        split at h
        · split at h
          rename_i cond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at cond
          obtain ⟨⟨⟨inBody, named⟩, unnamed⟩, allowed⟩ := cond
          exact .unwrapped inBody named unnamed hnodef hea heb allowed
          cases h
        · cases h
  | fuel + 1, env, .convert target value, _, r, h => by
    simp only [evalSourceValue] at h
    split at h
    · rename_i inBody
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨t, named, input, evaluated, admitted⟩ := h
      split at admitted
      · rename_i valid
        cases admitted
        exact .convert inBody named (evalSourceValue_sound file withMatch fuel env value _ _ evaluated) valid
      · cases admitted
    · cases h
  | fuel + 1, env, .range start upper _, type, r, h => by
    cases hi : file.rangeItem? type with
    | none => simp [evalSourceValue, hi] at h
    | some item =>
      cases ha : evalSourceValue file withMatch fuel env start item with
      | none => simp [evalSourceValue, hi, ha] at h
      | some a =>
        cases a <;> try (simp [evalSourceValue, hi, ha] at h; done)
        cases hb : evalSourceValue file withMatch fuel env upper item with
        | none => simp [evalSourceValue, hi, ha, hb] at h
        | some b =>
          cases b <;> try (simp [evalSourceValue, hi, ha, hb] at h; done)
          simp [evalSourceValue, hi, ha, hb] at h
          obtain ⟨ordered, rfl⟩ := h
          exact .range hi ordered
            (evalSourceValue_sound file withMatch fuel env start item _ ha)
            (evalSourceValue_sound file withMatch fuel env upper item _ hb)
  | fuel + 1, env, .list items _, type, r, h => by
    simp only [evalSourceValue, Option.map_eq_some_iff] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    exact .list (evalSourceItems_sound file withMatch fuel env items _ rs hrs)
  | fuel + 1, env, .call fn arguments, type, r, h => by
    simp only [evalSourceValue] at h
    split at h
    · rename_i f hf
      split at h
      · rename_i rs hrs
        exact .call hf (evalSourceArgs_sound file withMatch fuel env arguments _ rs hrs)
          (evalSourceBody_sound file withMatch fuel _ f.steps f.returnValue f.result.text r h)
      · cases h
    · cases h
  | fuel + 1, env, .listAppend target item name receiver, type, r, h => by
    cases endpoint : file.listItem? receiver with
    | none => simp [evalSourceValue, endpoint] at h
    | some itemType =>
      cases targetEv : evalSourceValue file withMatch fuel env target receiver with
      | none => simp [evalSourceValue, endpoint, targetEv] at h
      | some values =>
        cases values <;> try (simp [evalSourceValue, endpoint, targetEv] at h; done)
        simp only [evalSourceValue, endpoint, targetEv, Option.bind_some, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨last, lastEv, result⟩ := h
        split at result
        · rename_i admitted
          cases result
          exact .listAppend endpoint (evalSourceValue_sound file withMatch fuel env target receiver _ targetEv)
            (evalSourceValue_sound file withMatch fuel env item itemType last lastEv) admitted
        · cases result
  | fuel + 1, env, .method target fn arguments receiver, type, r, h => by
    simp only [evalSourceValue] at h
    split at h
    · rename_i f hf
      split at h
      · cases h
      rename_i hne
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, rs, hrs, h⟩ := h
      exact .method hf (by simpa using hne) (evalSourceValue_sound file withMatch fuel env target receiver a ha)
        (evalSourceArgs_sound file withMatch fuel env arguments _ rs hrs)
        (evalSourceBody_sound file withMatch fuel _ f.steps f.returnValue f.result.text r h)
    · cases h
  | fuel + 1, env, .forValue item collection collectionType acc initial body _, type, r, h => by
    cases withMatch
    · simp [evalSourceValue] at h
    · simp only [evalSourceValue, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨values, collectionRun, cursor, advanced, state, startRun, folded⟩ := h
      exact .forValue rfl (evalSourceValue_sound file true fuel env collection collectionType values collectionRun)
        advanced (evalSourceValue_sound file true fuel env initial type state startRun)
        (evalSourceFold_sound file true fuel env item.text acc.text body type cursor state r folded)
  | fuel + 1, env, .ifValue op left right operandType yes no _, type, r, h => by
    cases withMatch
    · simp [evalSourceValue] at h
    · simp only [evalSourceValue, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, h⟩ := h
      exact .ifValue rfl (evalSourceValue_sound file true fuel env left operandType a ha)
        (evalSourceValue_sound file true fuel env right operandType b hb)
        (evalSourceBody_sound file true fuel env _ _ type r h)
  | _ + 1, _, .matchValue _ (_ :: _) _ _, _, _, h
  | _ + 1, _, .matchCall .., _, _, h => by simp [evalSourceValue] at h
  | fuel + 1, env, .matchValue subject [] arms _, type, r, h => by
    cases withMatch
    · simp [evalSourceValue] at h
    · simp only [evalSourceValue, Bool.true_eq, ↓reduceIte] at h
      cases lookup : env.lookup subject.text with
      | some value =>
        rw [lookup] at h
        cases value <;> try contradiction
        rename_i tag fields
        obtain ⟨arm, harm, hr⟩ := Option.bind_eq_some_iff.mp h
        exact .matchLocal rfl lookup harm (evalSourceBody_sound file true fuel env _ _ type r hr)
      | none =>
        rw [lookup] at h
        cases declared : file.values.find? (·.name.text == subject.text) with
        | none => simp [declared] at h
        | some decl =>
          simp only [declared, Option.bind_some] at h
          cases value : evalSourceValue file true fuel [] decl.value decl.type.text with
          | none => rw [value] at h; contradiction
          | some answer =>
            rw [value] at h
            cases answer <;> try contradiction
            rename_i tag fields
            obtain ⟨arm, harm, hr⟩ := Option.bind_eq_some_iff.mp h
            exact .matchGlobal rfl lookup declared
              (evalSourceValue_sound file true fuel [] decl.value decl.type.text _ value) harm
              (evalSourceBody_sound file true fuel env _ _ type r hr)
termination_by fuel => (fuel, 0, 0)

/-- What `evalSourceItems` gives is what a list's items are. -/
theorem evalSourceItems_sound (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result)) :
    ∀ (vs : List Value) (type : String) (rs : List Result), evalSourceItems file withMatch fuel env vs type = some rs →
      SourceEvaluatesItems file withMatch env vs type rs
  | [], _, rs, h => by simp only [evalSourceItems, Option.some.injEq] at h; subst h; exact .nil
  | v :: vs, type, rs, h => by
    simp only [evalSourceItems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    exact .cons (evalSourceValue_sound file withMatch fuel env v type r hr) (evalSourceItems_sound file withMatch fuel env vs type rs' hrs)
termination_by vs => (fuel, 1, vs.length)

/-- What the evaluator gives parts is what they are. -/
theorem evalSourceFields_sound (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result)) :
    ∀ (fields : List (Name × Value)) (types : List String) (rs : List (String × Result)),
    evalSourceFields file withMatch fuel env fields types = some rs → SourceEvaluatesFields file withMatch env fields types rs
  | [], _, rs, h => by simp only [evalSourceFields, Option.some.injEq] at h; subst h; exact .nil
  | (name, value) :: fields, type :: types, rs, h => by
    simp only [evalSourceFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    exact .cons (evalSourceValue_sound file withMatch fuel env value type r hr)
      (evalSourceFields_sound file withMatch fuel env fields types rs' hrs)
  | _ :: _, [], _, h => by simp [evalSourceFields] at h
termination_by fields => (fuel, 1, fields.length)

/-- What the evaluator gives a call's values is what they are. -/
theorem evalSourceArgs_sound (file : File) (withMatch : Bool) (fuel : Nat) (env : List (String × Result)) :
    ∀ (values : List Value) (types : List String) (rs : List Result),
    evalSourceArgs file withMatch fuel env values types = some rs → SourceEvaluatesArgs file withMatch env values types rs
  | [], [], rs, h => by simp only [evalSourceArgs, Option.some.injEq] at h; subst h; exact .nil
  | [], _ :: _, _, h => by simp [evalSourceArgs] at h
  | value :: values, type :: types, rs, h => by
    simp only [evalSourceArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    exact .cons (evalSourceValue_sound file withMatch fuel env value type r hr)
      (evalSourceArgs_sound file withMatch fuel env values types rs' hrs)
  | _ :: _, [], _, h => by simp [evalSourceArgs] at h
termination_by values => (fuel, 1, values.length)

/-- What the evaluator gives a function's body is what it is. -/
theorem evalSourceBody_sound (file : File) (withMatch : Bool) (fuel : Nat) : ∀ (env : List (String × Result))
    (steps : List Step) (returnValue : Value) (type : String) (r : Result),
    evalSourceBody file withMatch fuel env steps returnValue type = some r →
      SourceEvaluatesBody file withMatch env steps returnValue type r
  | env, [], returnValue, type, r, h => by
    simp only [evalSourceBody] at h
    exact .ret (evalSourceValue_sound file withMatch fuel env returnValue type r h)
  | env, .bind name t value :: steps, returnValue, type, r, h => by
    simp only [evalSourceBody] at h
    split at h
    · rename_i a ha
      exact .bind (evalSourceValue_sound file withMatch fuel env value t.text a ha)
        (evalSourceBody_sound file withMatch fuel _ steps returnValue type r h)
    · cases h
  | env, .call .. :: _, _, _, _, h => by simp [evalSourceBody] at h
  | env, .ask .. :: _, _, _, _, h => by simp [evalSourceBody] at h
termination_by _ steps => (fuel, 2, steps.length)

/-- The cursor evaluator follows one source fold step for every retained turn. -/
theorem evalSourceFold_sound (file : File) (withMatch : Bool) (fuel : Nat)
    (env : List (String × Result)) (item acc : String) (body : ConditionalBranch Value)
    (type : String) (cursor : ForCursor) (state r : Result)
    (run : evalSourceFold file withMatch fuel env item acc body type cursor state = some r) :
    SourceEvaluatesFor file withMatch env item acc body type cursor state r := by
  rw [evalSourceFold] at run
  split at run
  · rename_i finished
    cases run
    exact .done finished
  · rename_i value rest advanced
    obtain ⟨next, evaluated, continued⟩ := Option.bind_eq_some_iff.mp run
    exact .next advanced (evalSourceBody_sound file withMatch fuel _
      (body.steps.getD []) body.result type next evaluated)
      (evalSourceFold_sound file withMatch fuel env item acc body type rest next r continued)
termination_by (fuel, 3, cursor.remaining)
decreasing_by
  · simp_wf
    exact .right _ (.left _ _ (by decide))
  · simp_wf
    exact .right _ (.right _ (ForCursor.advance_decreases (by assumption)))
end

abbrev evalValue_sound (file : File) := evalSourceValue_sound file false
abbrev evalFields_sound (file : File) := evalSourceFields_sound file false
abbrev evalArgs_sound (file : File) := evalSourceArgs_sound file false
abbrev evalItems_sound (file : File) := evalSourceItems_sound file false
abbrev evalBody_sound (file : File) := evalSourceBody_sound file false

-- #region runs
/-- A call `main` makes, as the reference records it (notebook:
reference/contracts): the contract, the operation, and each value given. -/
structure Call where
  contract : String
  operation : String
  arguments : List Result
  deriving Repr, DecidableEq

def Call.answerKey (c : Call) : Call :=
  { c with arguments := c.arguments.map Result.answerKey }

/-- A call as the reference writes it: `Console.print((x = 0, y = 0))`. -/
def Call.show (c : Call) : String :=
  c.contract ++ "." ++ c.operation ++ "(" ++ ", ".intercalate (c.arguments.map Result.show) ++ ")"

/-- What a value given to a call is: the value of a name in scope, or a part of
one. A name is `main`'s own value, or else a top-level value. -/
inductive Prints (file : File) : List (String × Result) → Value → Result → Prop where
  | local {env : List (String × Result)} {head : Name} {parts : List Name} {r result : Result} :
      env.lookup head.text = some r → r.project parts = some result →
      Prints file env (.path head parts) result
  | value {env : List (String × Result)} {head : Name} {parts : List Name} {v : ValueDecl}
      {r result : Result} :
      env.lookup head.text = none → file.values.find? (·.name.text == head.text) = some v →
      Evaluates file [] v.value v.type.text r → r.project parts = some result →
      Prints file env (.path head parts) result

/-- What the values given to a call are, each in turn. -/
inductive PrintsAll (file : File) (env : List (String × Result)) : List Value → List Result → Prop where
  | nil : PrintsAll file env [] []
  | cons {v : Value} {vs : List Value} {r : Result} {rs : List Result} :
      Prints file env v r → PrintsAll file env vs rs → PrintsAll file env (v :: vs) (r :: rs)

/-- A test's answer to a call: the call, and what it answers (notebook:
reference/contracts). -/
structure Answer where
  call : Call
  result : Result
  deriving Repr

/-- `RunsBody file answers returnValue type env steps lines r`: running an entry
point's steps, with its parameters and values so far in `env`, makes the calls
`lines`, in order, each call that asks for a value answered from `answers`; then
what it returns, `returnValue`, of `type`, is `r`. -/
inductive RunsBody (file : File) (answers : List Answer) (returnValue : Value) (type : String) :
    List (String × Result) → List Step → List Call → Result → Prop where
  | nil {env : List (String × Result)} {r : Result} :
      Evaluates file env returnValue type r → RunsBody file answers returnValue type env [] [] r
  | bind {env : List (String × Result)} {name t : Name} {value : Value} {steps : List Step}
      {a : Result} {lines : List Call} {r : Result} :
      Evaluates file env value t.text a →
      RunsBody file answers returnValue type ((name.text, a) :: env) steps lines r →
      RunsBody file answers returnValue type env (.bind name t value :: steps) lines r
  | call {env : List (String × Result)} {contract operation : Name} {arguments : List Value}
      {steps : List Step} {rs : List Result} {lines : List Call} {r : Result} :
      PrintsAll file env arguments rs → RunsBody file answers returnValue type env steps lines r →
      RunsBody file answers returnValue type env (.call contract operation arguments :: steps)
        (⟨contract.text, operation.text, rs⟩ :: lines) r
  | ask {env : List (String × Result)} {name t contract operation : Name} {arguments : List Value}
      {steps : List Step} {rs : List Result} {a : Result} {lines : List Call} {r : Result} :
      PrintsAll file env arguments rs →
      answers.find? (·.call == ⟨contract.text, operation.text, rs.map Result.answerKey⟩) = some ⟨⟨contract.text, operation.text, rs.map Result.answerKey⟩, a⟩ →
      RunsBody file answers returnValue type ((name.text, a) :: env) steps lines r →
      RunsBody file answers returnValue type env (.ask name t contract operation arguments :: steps)
        (⟨contract.text, operation.text, rs⟩ :: lines) r

/-- The values a test's answer gives a call, each at its parameter's type: a name in
scope, or a part of one, for an `any` parameter, as a call gives it. -/
inductive AnswerArgs (file : File) (env : List (String × Result)) :
    List Value → List ParamDecl → List Result → Prop where
  | nil : AnswerArgs file env [] [] []
  | any {v : Value} {vs : List Value} {p : ParamDecl} {ps : List ParamDecl} {r : Result}
      {rs : List Result} :
      p.type.text = "any" → Prints file env v r → AnswerArgs file env vs ps rs →
      AnswerArgs file env (v :: vs) (p :: ps) (r :: rs)
  | typed {v : Value} {vs : List Value} {p : ParamDecl} {ps : List ParamDecl} {r : Result}
      {rs : List Result} :
      p.type.text ≠ "any" → Evaluates file env v p.type.text r → AnswerArgs file env vs ps rs →
      AnswerArgs file env (v :: vs) (p :: ps) (r :: rs)

/-- What running a test records (notebook: reference/tests): the entry point it
calls and the values it gives, each call the entry point makes to a contract, in
order, and what it returns. -/
structure TestRecord where
  fn : String
  arguments : List Result
  calls : List Call
  returns : Result
  deriving Repr

/-- A test's record as the reference writes it, under the test's name. -/
def TestRecord.show (name : String) (t : TestRecord) : List String :=
  s!"test {name}" ::
    (s!"  {t.fn}(" ++ ", ".intercalate (t.arguments.map Result.show) ++ ")") ::
    t.calls.map (fun c => "  " ++ c.show) ++ [s!"  returns {t.returns.show}"]

/-- `RunsTestLines file answers env lines out`: a test's lines, with its answers and
values so far, run its entry point, recording `out`: each `let` is its value, each
answer is what its call answers, and the call gives the entry point its values and
runs it. -/
inductive RunsTestLines (file : File) :
    List Answer → List (String × Result) → List TestLine → TestRecord → Prop where
  | bind {answers : List Answer} {env : List (String × Result)} {name t : Name} {value : Value}
      {lines : List TestLine} {a : Result} {out : TestRecord} :
      Evaluates file env value t.text a → RunsTestLines file answers ((name.text, a) :: env) lines out →
      RunsTestLines file answers env (.bind name t value :: lines) out
  | answer {answers : List Answer} {env : List (String × Result)} {contract operation : Name}
      {arguments : List Value} {value : Value} {lines : List TestLine} {c : ContractDecl}
      {o : ContractOpDecl} {rs : List Result} {a : Result} {out : TestRecord} :
      file.contractNamed? contract.text = some c → c.opNamed? operation.text = some o →
      AnswerArgs file env arguments o.params rs → Evaluates file env value o.result.text a →
      RunsTestLines file (answers ++ [⟨⟨contract.text, operation.text, rs.map Result.answerKey⟩, a⟩]) env lines out →
      RunsTestLines file answers env (.answer contract operation arguments value :: lines) out
  | run {answers : List Answer} {env : List (String × Result)} {fn : Name} {arguments : List Value}
      {lines : List TestLine} {f : FnDecl} {rs : List Result} {calls : List Call} {r : Result} :
      file.fnNamed? fn.text = some f →
      EvaluatesArgs file env arguments (f.params.map (·.type.text)) rs →
      RunsBody file answers f.returnValue f.result.text (bindParams f.params rs) f.steps calls r →
      RunsTestLines file answers env (.run fn arguments :: lines) ⟨fn.text, rs, calls, r⟩

/-- Running a test records `out`. -/
def RunsTest (file : File) (t : TestDecl) (out : TestRecord) : Prop :=
  RunsTestLines file [] [] t.lines out

/-- `StopsBody file answers env steps c`: running an entry point's steps, as
`RunsBody` does, reaches a call `c` that asks for a value, and no answer gives one. -/
inductive StopsBody (file : File) (answers : List Answer) :
    List (String × Result) → List Step → Call → Prop where
  | bind {env : List (String × Result)} {name t : Name} {value : Value} {steps : List Step}
      {a : Result} {c : Call} :
      Evaluates file env value t.text a → StopsBody file answers ((name.text, a) :: env) steps c →
      StopsBody file answers env (.bind name t value :: steps) c
  | call {env : List (String × Result)} {contract operation : Name} {arguments : List Value}
      {steps : List Step} {rs : List Result} {c : Call} :
      PrintsAll file env arguments rs → StopsBody file answers env steps c →
      StopsBody file answers env (.call contract operation arguments :: steps) c
  | answered {env : List (String × Result)} {name t contract operation : Name}
      {arguments : List Value} {steps : List Step} {rs : List Result} {a : Result} {c : Call} :
      PrintsAll file env arguments rs →
      answers.find? (·.call == ⟨contract.text, operation.text, rs.map Result.answerKey⟩) = some ⟨⟨contract.text, operation.text, rs.map Result.answerKey⟩, a⟩ →
      StopsBody file answers ((name.text, a) :: env) steps c →
      StopsBody file answers env (.ask name t contract operation arguments :: steps) c
  | unanswered {env : List (String × Result)} {name t contract operation : Name}
      {arguments : List Value} {steps : List Step} {rs : List Result} :
      PrintsAll file env arguments rs →
      answers.find? (·.call == ⟨contract.text, operation.text, rs.map Result.answerKey⟩) = none →
      StopsBody file answers env (.ask name t contract operation arguments :: steps)
        ⟨contract.text, operation.text, rs⟩

/-- `StopsTestLines file answers env lines c`: a test's lines, run as
`RunsTestLines` runs them, stop at a call `c` no answer gives a value for. -/
inductive StopsTestLines (file : File) :
    List Answer → List (String × Result) → List TestLine → Call → Prop where
  | bind {answers : List Answer} {env : List (String × Result)} {name t : Name} {value : Value}
      {lines : List TestLine} {a : Result} {c : Call} :
      Evaluates file env value t.text a → StopsTestLines file answers ((name.text, a) :: env) lines c →
      StopsTestLines file answers env (.bind name t value :: lines) c
  | answer {answers : List Answer} {env : List (String × Result)} {contract operation : Name}
      {arguments : List Value} {value : Value} {lines : List TestLine} {cd : ContractDecl}
      {o : ContractOpDecl} {rs : List Result} {a : Result} {c : Call} :
      file.contractNamed? contract.text = some cd → cd.opNamed? operation.text = some o →
      AnswerArgs file env arguments o.params rs → Evaluates file env value o.result.text a →
      StopsTestLines file (answers ++ [⟨⟨contract.text, operation.text, rs.map Result.answerKey⟩, a⟩]) env lines c →
      StopsTestLines file answers env (.answer contract operation arguments value :: lines) c
  | run {answers : List Answer} {env : List (String × Result)} {fn : Name} {arguments : List Value}
      {lines : List TestLine} {f : FnDecl} {rs : List Result} {c : Call} :
      file.fnNamed? fn.text = some f →
      EvaluatesArgs file env arguments (f.params.map (·.type.text)) rs →
      StopsBody file answers (bindParams f.params rs) f.steps c →
      StopsTestLines file answers env (.run fn arguments :: lines) c

/-- Running a test stops at a call `c` that no answer gives a value for (X4). -/
def StopsTest (file : File) (t : TestDecl) (c : Call) : Prop :=
  StopsTestLines file [] [] t.lines c
-- #endregion runs

-- #region run
/-- What a value given to a call is, worked out. -/
def printValue (file : File) (env : List (String × Result)) : Value → Option Result
  | .path head parts =>
    match env.lookup head.text with
    | some r => r.project parts
    | none =>
      match file.values.find? (·.name.text == head.text) with
      | some v => (evalValue file evalFuel [] v.value v.type.text).bind (·.project parts)
      | none => none
  | _ => none

/-- What the values given to a call are, worked out. -/
def printAll (file : File) (env : List (String × Result)) : List Value → Option (List Result)
  | [] => some []
  | v :: vs =>
    match printValue file env v, printAll file env vs with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- What `printValue` gives is what is printed. -/
theorem printValue_sound (file : File) (env : List (String × Result)) (v : Value) (r : Result)
    (h : printValue file env v = some r) : Prints file env v r := by
  cases v with
  | path head parts =>
    simp only [printValue] at h
    split at h
    · rename_i r0 hl; exact .local hl h
    · rename_i hl
      split at h
      · rename_i w hw
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨r0, hr0, hp⟩ := h
        exact .value hl hw (evalValue_sound file _ [] w.value w.type.text r0 hr0) hp
      · cases h
  | _ => simp [printValue] at h

/-- What `printAll` gives is what the values are. -/
theorem printAll_sound (file : File) (env : List (String × Result)) :
    ∀ (vs : List Value) (rs : List Result), printAll file env vs = some rs → PrintsAll file env vs rs
  | [], rs, h => by simp [printAll] at h; subst h; exact .nil
  | v :: vs, rs, h => by
    simp only [printAll] at h
    split at h
    · rename_i r rs' hr hrs
      simp only [Option.some.injEq] at h
      subst h
      exact .cons (printValue_sound file env v r hr) (printAll_sound file env vs rs' hrs)
    · cases h

-- #endregion run

-- #region evaluates-proof
/-- Results for a function's parameters, each with its parameter's type's shape. -/
inductive ShapeArgs (file : File) : List Result → List ParamDecl → Prop where
  | nil : ShapeArgs file [] []
  | cons {r : Result} {rs : List Result} {p : ParamDecl} {ps : List ParamDecl} :
      HasShape file r p.type.text → ShapeArgs file rs ps → ShapeArgs file (r :: rs) (p :: ps)

/-- A node whose value is something with its type's shape: a top-level value, or a
defined operation, for any arguments of its type's shape. -/
def NodeOK (file : File) : Node → Prop
  | .value name => ∀ w, file.values.find? (·.name.text == name) = some w →
      ∃ r, Evaluates file [] w.value w.type.text r ∧ HasShape file r w.type.text
  | .op type op => ∀ p q body, file.definedOp? type op = some (p, q, body) →
      ∀ a b, HasShape file a type → HasShape file b type →
        ∃ r, Evaluates file [(p.text, a), (q.text, b)] body type r ∧ HasShape file r type
  | .fn name => ∀ f, file.fnNamed? name = some f → f.entry = false →
      ∀ rs, ShapeArgs file rs f.params →
        ∃ r, EvaluatesBody file (bindParams f.params rs) f.steps f.returnValue f.result.text r ∧
          HasShape file r f.result.text

/-- Parameters' results that match their types: the same names, and each result
with its parameter's type's shape. -/
def EnvOK (file : File) (env : List (String × String)) (envR : List (String × Result)) : Prop :=
  (∀ n, n ≠ "_" → (env.lookup n = none ↔ envR.lookup n = none)) ∧
    ∀ n type, env.lookup n = some type → ∃ r, envR.lookup n = some r ∧ HasShape file r type

/-- A name is in scope exactly when it is among the parameters' names. -/
theorem lookup_eq_none_iff_not_mem (env : List (String × String)) (n : String) :
    env.lookup n = none ↔ ¬ (env.map (·.1)).contains n := by
  rw [List.lookup_eq_none_iff]
  simp only [List.contains_iff_mem, List.mem_map, not_exists, not_and]
  constructor
  · intro h p hp heq; have := h p hp; simp_all
  · intro h p hp; have := h p hp; simp only [bne_iff_ne, ne_eq]; intro heq; exact this heq.symm

/-- Only a one-or-more list declares `first`. -/
def ListOK (file : File) : Prop :=
  ∀ type t item nonEmpty, file.typeNamed? type = some t → t.body = .list item nonEmpty →
    (type, Op.first) ∈ file.declaredOps → nonEmpty = true

private theorem evaluatedItems_length {file : File} {env : List (String × Result)} {type : String} :
    ∀ {values results}, EvaluatesItems file env values type results → results.length = values.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [evaluatedItems_length rest]

private theorem countPart_shape {file : File} {list : TypeDecl} {item : Name} {nonEmpty : Bool}
    {part result : String} {items : List Result}
    (body : list.body = .list item nonEmpty) (nonzero : nonEmpty = true → items ≠ [])
    (length : list.admits items.length = true) (found : file.countPartResult? list part = some result) :
    isCountPart part = true ∧ HasShape file (.number items.length) result := by
  unfold File.countPartResult? at found
  cases selected : countPartType? part with
  | none => simp [selected] at found
  | some name =>
    cases declared : file.typeNamed? name with
    | none => simp [selected, declared] at found
    | some t =>
      cases bounds : list.limits with
      | none => simp [selected, declared, TypeDecl.lengthBounds?, body, bounds] at found
      | some ends =>
        obtain ⟨lo, hi⟩ := ends
        have interval : list.lengthBounds? = some (max lo.text.toInt! (if nonEmpty then 1 else 0), hi.text.toInt!) := by
          simp [TypeDecl.lengthBounds?, body, bounds]
        by_cases fits : t.countFits (max lo.text.toInt! (if nonEmpty then 1 else 0)) hi.text.toInt! = true
        · have same : name = result := by simpa [selected, declared, interval, fits] using found
          subst result
          simp only [TypeDecl.admits, bounds, Bool.and_eq_true, decide_eq_true_eq] at length
          have lower : (if nonEmpty then 1 else 0) ≤ (items.length : Int) := by
            cases nonEmpty with
            | false => simp
            | true =>
              cases items with
              | nil => exact absurd rfl (nonzero rfl)
              | cons _ _ => simp; omega
          obtain ⟨rep, hrep, admitted⟩ := countFits_admitted fits (by omega) length.2
          exact ⟨by simp [isCountPart, selected], .number declared hrep admitted⟩
        · simp [selected, declared, interval, fits] at found

/-- Following parts of a result with a type's shape reaches a result with the shape
of the type the parts lead to. -/
theorem project_shape (file : File) (hl : ListOK file) : ∀ (parts : List Name) (r : Result) (type target : String),
    HasShape file r type → followParts file type parts = some target →
    ∃ r', r.project parts = some r' ∧ HasShape file r' target
  | [], r, type, target, hs, hf => by
    simp only [followParts, Option.some.injEq] at hf
    subst hf; exact ⟨r, rfl, hs⟩
  | part :: parts, r, type, target, hs, hf => by
    simp only [followParts] at hf
    cases ht : file.typeNamed? type with
    | none => rw [ht] at hf; cases hf
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | stored _ => rw [ht] at hf; cases hf
      | choices _ => rw [ht] at hf; cases hf
      | parts ps =>
        rw [ht] at hf
        simp only at hf
        cases hp : ps.find? (·.name.text == part.text) with
        | none => rw [hp] at hf; cases hf
        | some pd =>
          rw [hp] at hf
          cases hs with
          | number ht' hb => rw [ht] at ht'; cases ht'; cases hb
          | decimal ht' hb _ => rw [ht] at ht'; cases ht'; cases hb
          | text ht' hb _ => rw [ht] at ht'; cases ht'; cases hb
          | tag ht' hb _ _ => rw [ht] at ht'; cases ht'; cases hb
          | @parts fields _ _ ps' ht' hb hsp =>
            rw [ht] at ht'; cases ht'; cases hb
            obtain ⟨f, hf', hfs⟩ := shapeParts_lookup file fields ps part.text pd hsp hp
            obtain ⟨r', hr', hs'⟩ := project_shape file hl parts f pd.type.text target hfs hf
            exact ⟨r', by simp [Result.project, hf', hr'], hs'⟩
          | range found _ _ _ => simp [File.rangeItem?, ht] at found
          | list ht' hb _ _ _ => rw [ht] at ht'; cases ht'; cases hb
      | range item =>
        have endpoint : file.rangeItem? type = some item.text := by simp [File.rangeItem?, ht]
        cases hs with
        | range found _ a b =>
          rw [endpoint] at found
          cases found
          rw [ht] at hf
          by_cases first : part.text = "start"
          · simp [first] at hf
            obtain ⟨r', hr', hs'⟩ := project_shape file hl parts _ item.text target a hf
            exact ⟨r', by simp [rangeResult, Result.project, first, hr'], hs'⟩
          · by_cases last : part.text = "end"
            · simp [last] at hf
              obtain ⟨r', hr', hs'⟩ := project_shape file hl parts _ item.text target b hf
              exact ⟨r', by simp [rangeResult, Result.project, List.lookup, last, hr'], hs'⟩
            · simp [first, last] at hf
        | number seen body => rw [ht] at seen; cases seen; cases body
        | decimal seen body _ => rw [ht] at seen; cases seen; cases body
        | text seen body _ => rw [ht] at seen; cases seen; cases body
        | parts seen body _ => rw [ht] at seen; cases seen; cases body
        | tag seen body _ _ => rw [ht] at seen; cases seen; cases body
        | list seen body _ _ _ => rw [ht] at seen; cases seen; cases body
      | list item ne =>
        rw [ht] at hf
        simp only at hf
        cases hs with
        | number ht' hb => rw [ht] at ht'; cases ht'; cases hb
        | decimal ht' hb _ => rw [ht] at ht'; cases ht'; cases hb
        | text ht' hb _ => rw [ht] at ht'; cases ht'; cases hb
        | parts ht' hb _ => rw [ht] at ht'; cases ht'; cases hb
        | tag ht' hb _ _ => rw [ht] at ht'; cases ht'; cases hb
        | range found _ _ _ => simp [File.rangeItem?, ht] at found
        | @list items _ _ _ _ ht' hb hne lengthOK hsi =>
          rw [ht] at ht'; cases ht'; cases hb
          split at hf
          · rename_i granted
            have hfst := (Bool.and_eq_true_iff.mp granted).1
            have first := beq_iff_eq.mp hfst
            have hne' := hl type _ item _ ht rfl (by simpa using (Bool.and_eq_true_iff.mp granted).2)
            cases hsi with
            | nil => exact absurd rfl (hne hne')
            | @cons r0 rs _ hr0 _ =>
              obtain ⟨r', hr', hs'⟩ := project_shape file hl parts r0 item.text target hr0 hf
              exact ⟨r', by simp [Result.project, first, isCountPart, hr'], hs'⟩
          · split at hf
            · rename_i countType found
              obtain ⟨count, shape⟩ := countPart_shape rfl hne lengthOK found
              obtain ⟨r', hr', hs'⟩ := project_shape file hl parts (.number items.length) countType target shape hf
              exact ⟨r', by simp [Result.project, count, hr'], hs'⟩
            · cases hf
where
  /-- Parts with their declared shapes have the result the declared part's type
  says, under the part's name. -/
  shapeParts_lookup (file : File) : ∀ (fields : List (String × Result)) (ps : List PartDecl)
      (name : String) (pd : PartDecl), ShapeParts file fields ps →
      ps.find? (·.name.text == name) = some pd →
      ∃ f, fields.lookup name = some f ∧ HasShape file f pd.type.text
    | [], [], _, _, _, h => by simp at h
    | (n, r) :: fields, part :: ps, name, pd, hsp, h => by
      cases hsp with
      | cons hn hr hrest =>
        by_cases heq : part.name.text = name
        · have : pd = part := by simp [heq] at h; exact h.symm
          subst this
          exact ⟨r, by simp [hn, heq], hr⟩
        · have h' : ps.find? (·.name.text == name) = some pd := by
            simpa [List.find?_cons, heq] using h
          obtain ⟨f, hf, hs⟩ := shapeParts_lookup file fields ps name pd hrest h'
          refine ⟨f, ?_, hs⟩
          have : (name == n) = false := by simp [hn]; exact fun h => heq h.symm
          simp [List.lookup_cons, this, hf]
    | [], _ :: _, _, _, hsp, _ => by cases hsp
    | _ :: _, [], _, _, hsp, _ => by cases hsp

mutual
/-- A value with a type's shape is in the type's range, its parts included. -/
theorem shape_admits {file : File} {r : Result} {type : String} :
    HasShape file r type → admitsResult file type r = true
  | .number hn hb ha => by simp [admitsResult, hn, hb, ha]
  | .decimal hn hb hs => by simp [admitsResult, hn, hb, hs]
  | .text hn hb hs => by simp [admitsResult, hn, hb, hs]
  | .parts hn hb hs => by
    have inner := shapeParts_admits hs
    simp [admitsResult, hn, hb, inner]
  | .tag hn hb _ _ => by simp [admitsResult, hn, hb]
  | .list hn hb _ _ _ => by simp [admitsResult, hn, hb]
  | .range hr _ _ _ => by
    unfold admitsResult
    cases ht : file.typeNamed? type with
    | none => rfl
    | some t =>
      have hb : ∃ item, t.body = .range item := by
        simp only [File.rangeItem?, ht] at hr
        split at hr <;> simp_all
      obtain ⟨item, hb⟩ := hb
      simp [hb]

/-- Parts with their types' shapes are each in their types' ranges. -/
theorem shapeParts_admits {file : File} {fields : List (String × Result)} {ps : List PartDecl} :
    ShapeParts file fields ps → admitsParts file ps fields = true
  | .nil => by simp [admitsParts]
  | .cons hname hshape hrest => by
    have here := shape_admits hshape
    have rest := shapeParts_admits hrest
    simp [admitsParts, hname, here, rest]
end

/-- In a valid file, a type that declares `+` or `-` has no range (O2). -/
theorem arithmetic_unranged (file : File) (hv : Valid file) {type : String} {op : Op} {t : TypeDecl}
    (hd : Declares file type op) (leaves : op = .plus ∨ op = .minus ∨ op = .divide ∨ op = .times) (ht : file.typeNamed? type = some t) :
    t.limits = none := by
  obtain ⟨hmem, hname⟩ := typeNamed?_mem ht
  have hvt := hv.1 t (by simpa [File.allTypes, builtinTypes] using hmem)
  obtain ⟨_, _, _, hlimits, hranged⟩ := hvt
  cases hl : t.limits with
  | none => rfl
  | some ends =>
    exfalso
    obtain ⟨d, hdm, hdt, hop⟩ := hd
    obtain ⟨t', ht', hform, _⟩ := hv.2.2.2.2.2.1 d hdm
    rw [hdt, ht] at ht'
    cases ht'
    unfold rangedOpsOK at hranged
    simp only [hl, Option.isNone_some, Bool.false_or, List.all_eq_true] at hranged
    have hd' := hranged d hdm
    rw [hdt, ← hname] at hd'
    simp only [bne_self_eq_false, Bool.false_or] at hd'
    cases hf : d.form with
    | defined o _ _ _ =>
      rw [hf] at hform
      cases hb : t.body <;> simp [hb, limitsOK, hl, FormFits] at hlimits hform
    | short ops =>
      rw [hf] at hd'
      simp only [OpDecl.symbols, hf, List.mem_map] at hop
      obtain ⟨o, ho, hoop⟩ := hop
      have := List.all_eq_true.mp hd' o ho
      rcases leaves with h | h | h | h <;> simp [leavesRange, hoop, h] at this

/-- A type a valid file declares an operation for has a defined operation, when it
has parts; and it has no choices, which take comparisons alone. -/
theorem declares_form (file : File) (hv : Valid file) (type : String) (op : Op)
    (hd : Declares file type op) (ordinary : op.isComparison = false) (t : TypeDecl) (ht : file.typeNamed? type = some t) :
    (∀ ps, t.body = .parts ps → ∃ x, file.definedOp? type op = some x) ∧
      (∀ cs, t.body ≠ .choices cs) ∧ (∀ r, t.body = .stored r → r.text = "int" ∨ r.text = "long") ∧
      ∀ item ne, t.body = .list item ne → op.onList = true := by
  obtain ⟨d, hdm, hdt, hop⟩ := hd
  obtain ⟨t', ht', hform, _⟩ := hv.2.2.2.2.2.1 d hdm
  rw [hdt, ht] at ht'
  cases ht'
  refine ⟨fun ps hb => ?_, fun cs hcs => ?_, fun r hr => ?_, fun item ne hl => ?_⟩
  · rw [hb] at hform
    cases hf : d.form with
    | short _ => rw [hf] at hform; cases hform
    | defined o p q body =>
      have ho : o.op = op := by
        simp only [OpDecl.symbols, hf, List.map_cons, List.map_nil, List.mem_singleton] at hop
        exact hop.symm
      cases hx : file.definedOp? type op with
      | some x => exact ⟨x, rfl⟩
      | none =>
        unfold File.definedOp? at hx
        have := List.findSome?_eq_none_iff.mp hx d hdm
        simp [hf, hdt, ho] at this
  · rw [hcs] at hform
    cases hf : d.form <;> rw [hf] at hform
    · rename_i ops
      have ho : ∃ o ∈ ops, o.op = op := by simpa [OpDecl.symbols, hf] using hop
      obtain ⟨o, member, rfl⟩ := ho
      have := hform o member
      simp_all [Op.isComparison]
    · exact hform
  · rw [hr] at hform
    cases hf : d.form <;> rw [hf] at hform
    · rename_i ops
      rcases hform with ⟨integer, _⟩ | ⟨wide, _⟩ | ⟨_, comparisons⟩
      · exact .inl integer
      · exact .inr wide
      · have ho : ∃ o ∈ ops, o.op = op := by simpa [OpDecl.symbols, hf] using hop
        obtain ⟨o, member, rfl⟩ := ho
        have := comparisons o member
        simp_all [Op.isComparison]
    · exact hform.elim
  · rw [hl] at hform
    cases hf : d.form with
    | short ops =>
      rw [hf] at hform
      have ho : ∃ o ∈ ops, o.op = op := by
        simpa [OpDecl.symbols, hf] using hop
      obtain ⟨o, hom, rfl⟩ := ho
      have granted := (hform o hom).1
      cases hop : o.op <;> simp_all [Op.grantedOnList, Op.onList, Op.isComparison, Op.isEquality]
    | defined o p q body => rw [hf] at hform; exact hform.elim

/-- A valid file's lists are as `ListOK` says. -/
theorem valid_listOK (file : File) (hv : Valid file) : ListOK file := by
  intro type t item ne ht hb hdecl
  simp only [File.declaredOps, List.mem_flatMap, List.mem_map] at hdecl
  obtain ⟨d, hdm, o, ho, heq⟩ := hdecl
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hdt, hop⟩ := heq
  obtain ⟨t', ht', hform, _⟩ := hv.2.2.2.2.2.1 d hdm
  rw [hdt, ht] at ht'
  cases ht'
  rw [hb] at hform
  cases hf : d.form with
  | short ops =>
    rw [hf] at hform
    have ho' : o ∈ ops := by simpa [OpDecl.symbols, hf] using ho
    exact (hform o ho').2 hop
  | defined o p q body => rw [hf] at hform; exact hform.elim

/-- `_` is no name a file declares. -/
theorem not_validLowerName_underscore : ¬ ValidLowerName "_" := by
  rintro ⟨first, rest, h, hl, _⟩
  simp only [show "_".toList = ['_'] from rfl, List.cons.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact absurd hl (by unfold IsAsciiLower; decide)

theorem ne_underscore {name : String} (h : ValidLowerName name) : name ≠ "_" := by
  rintro rfl; exact not_validLowerName_underscore h

/-- A top-level value's name is never `_`. -/
theorem value_ne_underscore (file : File) (hv : Valid file) {n : String} {w : ValueDecl}
    (hw : file.values.find? (·.name.text == n) = some w) : n ≠ "_" := by
  have hm := List.mem_of_find?_eq_some hw
  have hn : w.name.text = n := by simpa using List.find?_some hw
  rw [← hn]; exact ne_underscore (hv.2.2.2.1 w hm).1

mutual
/-- A value that fits its type, with parameters' results that match their types and
everything it depends on something, is something with its type's shape. -/
theorem fits_evaluates (file : File) (hv : Valid file) (env : List (String × String))
    (envR : List (String × Result)) (he : EnvOK file env envR) {test : Bool} :
    ∀ {v : Value} {type : String}, Fits file test env v type →
      (∀ d ∈ v.deps file (env.map (·.1)) type, NodeOK file d) →
      ∃ r, Evaluates file envR v type r ∧ HasShape file r type
  | _, _, .number hn hb numeric _ lo hi ha _, _ =>
    ⟨_, .number, .number hn hb (literal_storedNumberAdmitted lo hi ha numeric)⟩
  | _, _, .decimal hn hb hs _, _ => ⟨_, .decimal, .decimal hn hb hs⟩
  | _, _, .text hn hb hs _, _ => ⟨_, .text, .text hn hb hs⟩
  | .parts fields _, type, .parts (t := t) (parts := ps) hn hb _ hfp, hdeps => by
    have htypes : file.partTypes type = ps.map (·.type.text) := by
      obtain ⟨tn, tb⟩ := t; simp only at hb; subst hb; simp [File.partTypes, hn]
    simp only [Value.deps, htypes] at hdeps
    obtain ⟨rs, hev, hs⟩ := fitsParts_evaluates file hv env envR he hfp hdeps
    exact ⟨_, .parts (by rw [htypes]; exact hev), .parts hn hb hs⟩
  | .tag tag fields, type, .tag (t := t) (choices := cs) (choice := c) hn hb hc _ hfp, hdeps => by
    have hco : choiceOf? file type tag.text = some c := by
      obtain ⟨tn, tb⟩ := t; simp only at hb; subst hb; simp [choiceOf?, hn, hc]
    have htypes : file.choicePartTypes type tag.text = c.parts.map (·.type.text) := by
      simp [File.choicePartTypes, hco]
    simp only [Value.deps, htypes] at hdeps
    obtain ⟨rs, hev, hs⟩ := fitsParts_evaluates file hv env envR he hfp hdeps
    exact ⟨_, .tag (by rw [htypes]; exact hev), .tag hn hb hc hs⟩
  | .path tag [], type, .tagAlone (choice := c) hc hp _, _ => by
    refine ⟨_, .tagAlone hc, ?_⟩
    unfold choiceOf? at hc
    split at hc
    · rename_i t cs hn
      exact .tag hn rfl hc (by rw [hp]; exact .nil)
    · cases hc
  | .path head parts, type, .path (type := htype) hcond hnt hf, hdeps => by
    cases hl : env.lookup head.text with
    | some ty =>
      have : htype = ty := by simp [nameType, hl] at hnt; exact hnt.symm
      subst this
      obtain ⟨r, hr, hs⟩ := he.2 _ _ hl
      obtain ⟨r', hr', hs'⟩ := project_shape file (valid_listOK file hv) parts r _ type hs hf
      exact ⟨r', .param hcond hr hr' (shape_admits hs'), hs'⟩
    | none =>
      simp only [nameType, hl, Option.map_eq_some_iff] at hnt
      obtain ⟨w, hw, hwt⟩ := hnt
      have hnot : (env.map (·.1)).contains head.text = false := by
        simpa using (lookup_eq_none_iff_not_mem env head.text).mp hl
      have hmem : Node.value head.text ∈ (Value.path head parts).deps file (env.map (·.1)) type := by
        simp only [Value.deps, hnot, Bool.false_eq_true, ↓reduceIte]
        cases parts with
        | nil => simp [hcond rfl]
        | cons _ _ => simp
      obtain ⟨rw, hrw, hsw⟩ := hdeps _ hmem w hw
      rw [hwt] at hsw
      obtain ⟨r', hr', hs'⟩ := project_shape file (valid_listOK file hv) parts rw _ type hsw hf
      exact ⟨r', .value hcond ((he.1 _ (value_ne_underscore file hv hw)).mp hl) hw (hwt ▸ hrw) hr' (shape_admits hs'), hs'⟩
  | .binary op left right, type, .binary hd hno hl hr division, hdeps => by
    simp only [Value.deps, List.mem_cons, List.mem_append] at hdeps
    obtain ⟨a, hea, hsa⟩ := fits_evaluates file hv env envR he hl (fun d h => hdeps d (Or.inr (Or.inl h)))
    obtain ⟨b, heb, hsb⟩ := fits_evaluates file hv env envR he hr (fun d h => hdeps d (Or.inr (Or.inr h)))
    cases hsa with
    | @number n _ t rep hn hbody admitted =>
      cases hsb with
      | @number divisor _ _ _ hn' _ _ =>
        have leaves : op.op = .plus ∨ op.op = .minus ∨ op.op = .divide ∨ op.op = .times := by
          cases h : op.op <;> simp_all [Op.onList, Op.isComparison, Op.isEquality, Op.isOrdering]
        have unranged := arithmetic_unranged file hv hd leaves hn
        have permitted : op.op.canEvaluate divisor = true := by
          by_cases h : op.op = .divide
          · have literal : ∃ text pos, right = .number text pos ∧ text.toInt! ≠ 0 := by
              cases right <;> simp_all [literalDivisionOK]
            obtain ⟨text, pos, rfl, nz⟩ := literal
            cases heb
            simpa [Op.canEvaluate, h] using nz
          · simp [Op.canEvaluate, h]
        refine ⟨_, .primitive hn hbody hea heb permitted, .number hn hbody ?_⟩
        by_cases wide : rep.text = "long"
        · have machine := isLong_of_stored hn hbody wide
          have fits : InSignedLong (op.op.arithmetic (file.isLong type) n divisor) := by
            rcases leaves with opEq | opEq | opEq | opEq <;>
              simp only [opEq, machine, Op.arithmetic, ite_true] <;> apply wrapInteger_signed
          simp [storedNumberAdmitted, TypeDecl.admits, unranged, wide, fits]
        · have narrow : rep.text = "int" := by
            simp [storedNumberAdmitted, wide] at admitted
            exact admitted.1
          simp [storedNumberAdmitted, TypeDecl.admits, unranged, narrow]
      | decimal hn' hb' hs' =>
        rw [hn] at hn'; cases hn'; rw [hbody] at hb'; cases hb'
        have := (declares_form file hv type op.op hd (Bool.or_eq_false_iff.mp hno).2 t hn).2.2.1 rep hbody
        rcases this with h | h <;> rw [h] at hs' <;> contradiction
      | text hn' hb' hs' =>
        rw [hn] at hn'; cases hn'; rw [hbody] at hb'; cases hb'
        have := (declares_form file hv type op.op hd (Bool.or_eq_false_iff.mp hno).2 t hn).2.2.1 rep hbody
        rcases this with h | h <;> rw [h] at hs' <;> contradiction
      | parts hn' hb' _ => rw [hn] at hn'; cases hn'; rw [hbody] at hb'; cases hb'
      | tag hn' hb' _ _ => rw [hn] at hn'; cases hn'; rw [hbody] at hb'; cases hb'
      | list hn' hb' _ _ _ => rw [hn] at hn'; cases hn'; rw [hbody] at hb'; cases hb'
      | range found _ _ _ =>
        obtain ⟨tn, body⟩ := t
        simp only at hbody
        subst body
        simp [File.rangeItem?, hn] at found
    | range found _ _ _ =>
      obtain ⟨d, member, same, _⟩ := hd
      obtain ⟨t, named, form, _⟩ := hv.2.2.2.2.2.1 d member
      rw [same] at named
      cases t with
      | mk name body =>
        cases body <;> simp [File.rangeItem?, named] at found
        exfalso
        cases hdform : d.form <;> rw [hdform] at form <;> exact form
    | @list _ _ t item ne hn hbody _ _ _ =>
      have := (declares_form file hv type op.op hd (Bool.or_eq_false_iff.mp hno).2 t hn).2.2.2 item ne hbody
      have notList := (Bool.or_eq_false_iff.mp hno).1
      rw [this] at notList; cases notList
    | @decimal _ _ t rep hn hbody hs =>
      have := (declares_form file hv type op.op hd (Bool.or_eq_false_iff.mp hno).2 t hn).2.2.1 rep hbody
      rcases this with h | h <;> rw [h] at hs <;> contradiction
    | @text _ _ t rep hn hbody hs =>
      have := (declares_form file hv type op.op hd (Bool.or_eq_false_iff.mp hno).2 t hn).2.2.1 rep hbody
      rcases this with h | h <;> rw [h] at hs <;> contradiction
    | @parts fields _ t ps hn hbody _ =>
      obtain ⟨⟨p, q, body⟩, hdef⟩ := (declares_form file hv type op.op hd (Bool.or_eq_false_iff.mp hno).2 t hn).1 ps hbody
      obtain ⟨r, her, hsr⟩ := hdeps (.op type op.op) (Or.inl rfl) p q body hdef _ _
        (.parts hn hbody (by assumption)) hsb
      exact ⟨r, .defined hdef hea heb her, hsr⟩
    | @tag _ _ _ t cs _ hn hbody _ _ =>
      exact absurd hbody ((declares_form file hv type op.op hd (Bool.or_eq_false_iff.mp hno).2 t hn).2.1 cs)

  | .call fn arguments, type, .call (f := f) hf hent hr ha, hdeps => by
    have htypes : file.paramTypes fn.text = f.params.map (·.type.text) := by
      simp [File.paramTypes, hf]
    simp only [Value.deps, htypes, List.mem_cons] at hdeps
    obtain ⟨rs, hev, hs⟩ := fitsArgs_evaluates file hv env envR he ha (fun d h => hdeps d (Or.inr h))
    obtain ⟨r, hb, hsr⟩ := hdeps (.fn fn.text) (Or.inl rfl) f hf hent rs hs
    exact ⟨r, .call hf hev hb, hr ▸ hsr⟩
  | .listAppend target item methodName type, _, .listAppend endpoint unbounded lhs rhs _, hdeps => by
    simp only [Value.deps, endpoint, Option.getD_some, List.mem_append] at hdeps
    obtain ⟨value, leftEv, leftShape⟩ :=
      fits_evaluates file hv env envR he lhs (fun d h => hdeps d (Or.inl h))
    obtain ⟨last, rightEv, rightShape⟩ :=
      fits_evaluates file hv env envR he rhs (fun d h => hdeps d (Or.inr h))
    obtain ⟨items, rfl, shaped⟩ := append_preserves_shape endpoint unbounded leftShape rightShape
    have admitted : file.appendLengthAdmitted type items.length = true := by
      obtain ⟨decl, _, _, named, _, _⟩ := File.listItem_some endpoint
      have unbounded : decl.limits = none := by
        simpa [File.unboundedLength, named] using unbounded
      simp [File.appendLengthAdmitted, named, TypeDecl.admits, unbounded]
    exact ⟨_, .listAppend endpoint leftEv rightEv admitted, shaped⟩
  | .method target fn arguments receiver, type,
      .method (f := f) (recv := recv) (params := params) _ hf _ hent hr hp hrt hft hargs, hdeps => by
    have htypes : file.paramTypes (methodKey receiver fn.text) = recv.type.text :: params.map (·.type.text) := by
      simp [File.paramTypes, hf, hp]
    simp only [Value.deps, htypes, List.drop_succ_cons, List.drop_zero, List.mem_cons,
      List.mem_append] at hdeps
    obtain ⟨a, hea, hsa⟩ := fits_evaluates file hv env envR he hft (fun d h => hdeps d (Or.inr (Or.inl h)))
    obtain ⟨rs, hev, hs⟩ := fitsArgs_evaluates file hv env envR he hargs (fun d h => hdeps d (Or.inr (Or.inr h)))
    have hsh : ShapeArgs file (a :: rs) f.params := by
      rw [hp]; exact .cons (by rw [hrt]; exact hsa) hs
    obtain ⟨r, hb, hsr⟩ := hdeps (.fn (methodKey receiver fn.text)) (Or.inl rfl) f hf hent (a :: rs) hsh
    exact ⟨r, .method hf (by simp [hp]) hea (by rw [hp]; exact hev) hb, hr ▸ hsr⟩
  | .range start upper _, type, .range item ordered left right _, _ => by
    cases start <;> cases upper <;> try contradiction
    simp [literalRangeOrder] at ordered
    cases left with
    | number ha ba an _ alo ahi aa _ =>
      cases right with
      | number hb bb bn _ blo bhi ab _ =>
        exact ⟨_, .range item ordered .number .number, .range item ordered
          (.number ha ba (literal_storedNumberAdmitted alo ahi aa an))
          (.number hb bb (literal_storedNumberAdmitted blo bhi ab bn))⟩
  | .list items _, type, .list (t := t) (item := item) hn hb hne lengthOK _ hfi _, hdeps => by
    have hitem : file.listItem? type = some item.text := by
      obtain ⟨tn, tb⟩ := t; simp only at hb; subst hb; simp [File.listItem?, hn]
    simp only [Value.deps, hitem, Option.getD_some] at hdeps
    obtain ⟨rs, hev, hs⟩ := fitsItems_evaluates file hv env envR he hfi hdeps
    have sameLength := evaluatedItems_length hev
    refine ⟨_, .list (by rw [hitem]; exact hev), .list hn hb (fun h hrs => ?_) (by rwa [sameLength]) hs⟩
    subst hrs
    cases hev
    exact hne h rfl

/-- A list's items that fit the item type are something, each with its shape. -/
theorem fitsItems_evaluates (file : File) (hv : Valid file) (env : List (String × String))
    (envR : List (String × Result)) (he : EnvOK file env envR) {test : Bool} :
    ∀ {vs : List Value} {type : String}, FitsItems file test env vs type →
      (∀ d ∈ Value.argDeps file (env.map (·.1)) vs (vs.map fun _ => type), NodeOK file d) →
      ∃ rs, EvaluatesItems file envR vs type rs ∧ ShapeItems file rs type
  | _, _, .nil, _ => ⟨[], .nil, .nil⟩
  | v :: vs, type, .cons hf hrest, hdeps => by
    simp only [List.map_cons, Value.argDeps, List.mem_append] at hdeps
    obtain ⟨r, her, hsr⟩ := fits_evaluates file hv env envR he hf (fun d h => hdeps d (Or.inl h))
    obtain ⟨rs, hers, hsrs⟩ := fitsItems_evaluates file hv env envR he hrest
      (fun d h => hdeps d (Or.inr h))
    exact ⟨_, .cons her hers, .cons hsr hsrs⟩

/-- Given parts that fit their declared parts are something, each with its part's
type's shape. -/
theorem fitsParts_evaluates (file : File) (hv : Valid file) (env : List (String × String))
    (envR : List (String × Result)) (he : EnvOK file env envR) {test : Bool} :
    ∀ {fields : List (Name × Value)} {ps : List PartDecl}, FitsParts file test env fields ps →
      (∀ d ∈ Value.fieldDeps file (env.map (·.1)) fields (ps.map (·.type.text)), NodeOK file d) →
      ∃ rs, EvaluatesFields file envR fields (ps.map (·.type.text)) rs ∧ ShapeParts file rs ps
  | _, _, .nil, _ => ⟨[], .nil, .nil⟩
  | (name, value) :: fields, part :: ps, .cons hn hf hrest, hdeps => by
    simp only [List.map_cons, Value.fieldDeps, List.mem_append] at hdeps
    obtain ⟨r, her, hsr⟩ := fits_evaluates file hv env envR he hf (fun d h => hdeps d (Or.inl h))
    obtain ⟨rs, hers, hsrs⟩ := fitsParts_evaluates file hv env envR he hrest
      (fun d h => hdeps d (Or.inr h))
    exact ⟨_, .cons her hers, .cons hn hsr hsrs⟩

/-- A call's values that fit its parameters are something, each with its
parameter's type's shape. -/
theorem fitsArgs_evaluates (file : File) (hv : Valid file) (env : List (String × String))
    (envR : List (String × Result)) (he : EnvOK file env envR) {test : Bool} :
    ∀ {values : List Value} {ps : List ParamDecl}, FitsArgs file test env values ps →
      (∀ d ∈ Value.argDeps file (env.map (·.1)) values (ps.map (·.type.text)), NodeOK file d) →
      ∃ rs, EvaluatesArgs file envR values (ps.map (·.type.text)) rs ∧ ShapeArgs file rs ps
  | _, _, .nil, _ => ⟨[], .nil, .nil⟩
  | value :: values, p :: ps, .cons hf hrest, hdeps => by
    simp only [List.map_cons, Value.argDeps, List.mem_append] at hdeps
    obtain ⟨r, her, hsr⟩ := fits_evaluates file hv env envR he hf (fun d h => hdeps d (Or.inl h))
    obtain ⟨rs, hers, hsrs⟩ := fitsArgs_evaluates file hv env envR he hrest
      (fun d h => hdeps d (Or.inr h))
    exact ⟨_, .cons her hers, .cons hsr hsrs⟩
end

/-- Declaring a value with its type's shape keeps the names in scope matching. -/
theorem envOK_cons (file : File) {env : List (String × String)} {envR : List (String × Result)}
    (he : EnvOK file env envR) (n type : String) (r : Result) (hs : HasShape file r type) :
    EnvOK file ((n, type) :: env) ((n, r) :: envR) := by
  refine ⟨fun m hm => ?_, fun m ty h => ?_⟩
  · simp only [List.lookup_cons]
    split <;> simp [he.1 m hm]
  · simp only [List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨r, by simp_all, hs⟩
    · obtain ⟨r', hr', hs'⟩ := he.2 m ty h
      exact ⟨r', by simp_all, hs'⟩

/-- A function's parameters bound to results with their types' shapes match its
scope. -/
theorem envOK_bind (file : File) : ∀ (ps : List ParamDecl) (rs : List Result), ShapeArgs file rs ps →
    EnvOK file (ps.map fun p => (p.name.text, p.type.text)) (bindParams ps rs)
  | [], [], _ => ⟨fun _ _ => by simp [bindParams], fun _ _ h => by simp at h⟩
  | p :: ps, r :: rs, .cons hs hrest => by
    simp only [List.map_cons, bindParams]
    exact envOK_cons file (envOK_bind file ps rs hrest) _ _ r hs

/-- The body of a function that is no entry point, valid and with everything it
depends on something, gives something of its result's shape. -/
theorem body_evaluates (file : File) (hv : Valid file) (result : String) (returnValue : Value) :
    ∀ (steps : List Step) (env : List (String × String)) (envR : List (String × Result)),
    EnvOK file env envR → ValidSteps file [] result returnValue env steps →
    (∀ d ∈ stepsDeps file returnValue result (env.map (·.1)) steps, NodeOK file d) →
    ∃ r, EvaluatesBody file envR steps returnValue result r ∧ HasShape file r result
  | [], env, envR, he, hs, hdeps => by
    obtain ⟨r, her, hsr⟩ := fits_evaluates file hv env envR he hs
      (fun d h => hdeps d (by simpa [stepsDeps] using h))
    exact ⟨r, .ret her, hsr⟩
  | .bind name t value :: steps, env, envR, he, hs, hdeps => by
    obtain ⟨_, _, _, _, hfit, hrest⟩ := hs
    simp only [stepsDeps, List.mem_append] at hdeps
    obtain ⟨a, hea, hsa⟩ := fits_evaluates file hv env envR he hfit (fun d h => hdeps d (Or.inl h))
    obtain ⟨r, hb, hsr⟩ := body_evaluates file hv result returnValue steps _ _
      (envOK_cons file he name.text t.text a hsa) hrest
      (fun d h => hdeps d (Or.inr (by simpa using h)))
    exact ⟨r, .bind hea hb, hsr⟩
  | .call .. :: _, _, _, _, hs, _ => by
    obtain ⟨_, hneed, _⟩ := hs
    simp at hneed

/-- In a valid file, nothing depends on itself: following what any node depends on
always ends. -/
theorem valid_acc (file : File) (hv : Valid file) (n : Node) : Acc (DependsOn file) n := by
  by_cases hn : n ∈ file.nodes
  · exact hv.2.2.2.2.2.2.2.1 n hn
  · have : n.deps file = [] := by
      refine Classical.byContradiction fun h => hn (mem_nodes_of_deps file n h)
    exact Acc.intro n fun a ha => by unfold DependsOn at ha; rw [this] at ha; cases ha

/-- In a valid file, every node is something with its type's shape. -/
theorem valid_nodeOK (file : File) (hv : Valid file) (n : Node) : NodeOK file n := by
  induction valid_acc file hv n with
  | intro n _ ih =>
    cases n with
    | value name =>
      intro w hw
      have hwm := List.mem_of_find?_eq_some hw
      obtain ⟨_, _, _, hfit⟩ := hv.2.2.2.1 w hwm
      have hdeps : (Node.value name).deps file = w.value.deps file [] w.type.text := by
        simp [Node.deps, hw]
      exact fits_evaluates file hv [] [] ⟨fun _ _ => by simp, fun _ _ h => by simp at h⟩ hfit
        (fun d hd => ih d (by unfold DependsOn; rw [hdeps]; exact hd))
    | op type o =>
      intro p q body hdef a b ha hb
      have hdeps : (Node.op type o).deps file = body.deps file [p.text, q.text] type := by
        simp [Node.deps, hdef]
      obtain ⟨d, hdm, hfd⟩ := List.exists_of_findSome?_eq_some hdef
      split at hfd
      · rename_i o' p' q' body' hform
        split at hfd
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hfd
          obtain ⟨hp, hq, hbd⟩ := hfd
          obtain ⟨t, _, _, hrest⟩ := hv.2.2.2.2.2.1 d hdm
          rw [hform] at hrest
          obtain ⟨_, _, hfit⟩ := hrest
          rw [hc.1, hp, hq, hbd] at hfit
          have he : EnvOK file [(p.text, type), (q.text, type)] [(p.text, a), (q.text, b)] := by
            refine ⟨fun n _ => ?_, fun n ty h => ?_⟩
            · simp only [List.lookup_cons, List.lookup_nil]
              split <;> (try split) <;> simp
            · simp only [List.lookup_cons, List.lookup_nil] at h ⊢
              split at h
              · cases h; exact ⟨a, rfl, ha⟩
              · split at h
                · cases h; exact ⟨b, by simp_all, hb⟩
                · cases h
          exact fits_evaluates file hv _ _ he hfit
            (fun d hd => ih d (by unfold DependsOn; rw [hdeps]; simpa using hd))
        · cases hfd
      · cases hfd
    | fn name =>
      intro f hf hentry rs hs
      have hfm : f ∈ file.fns := List.mem_of_find?_eq_some hf
      obtain ⟨_, _, _, _, _, _, _, _, hF4, _, _, _, _, hsteps⟩ := hv.2.2.2.2.2.2.2.2.1 f hfm
      have hneeds : f.needs = [] := hF4 hentry
      rw [hneeds] at hsteps
      have hdeps : (Node.fn name).deps file =
          stepsDeps file f.returnValue f.result.text (f.params.map (·.name.text)) f.steps := by
        simp [Node.deps, hf, hentry]
      exact body_evaluates file hv _ _ f.steps _ _ (envOK_bind file f.params rs hs) hsteps
        (fun d hd => ih d (by unfold DependsOn; rw [hdeps]; simpa [FnDecl.scope, Function.comp_def] using hd))

-- #region valid-evaluates
/-- Every valid file evaluates: each value is something, with its type's shape. -/
theorem valid_evaluates (file : File) (hv : Valid file) :
    ∀ v ∈ file.values, ∃ r, Evaluates file [] v.value v.type.text r ∧ HasShape file r v.type.text := by
  intro v hvm
  obtain ⟨_, _, _, hfit⟩ := hv.2.2.2.1 v hvm
  exact fits_evaluates file hv [] [] ⟨fun _ _ => by simp, fun _ _ h => by simp at h⟩ hfit
    (fun d _ => valid_nodeOK file hv d)
-- #endregion valid-evaluates

/-- A value that fits a parameter is something. -/
theorem argFits_prints (file : File) (hv : Valid file) (env : List (String × String))
    (envR : List (String × Result)) (he : EnvOK file env envR) (type : String) :
    ∀ (v : Value), ArgFits file env type v → ∃ r, Prints file envR v r
  | .path head parts, harg => by
    obtain ⟨t, hnt, target, ht, _⟩ := harg
    cases hlk : env.lookup head.text with
    | some ty =>
      have : t = ty := by simp [nameType, hlk] at hnt; exact hnt.symm
      subst this
      obtain ⟨r0, hr0, hs0⟩ := he.2 _ _ hlk
      obtain ⟨r, hr, _⟩ := project_shape file (valid_listOK file hv) parts r0 _ target hs0 ht
      exact ⟨r, .local hr0 hr⟩
    | none =>
      simp only [nameType, hlk, Option.map_eq_some_iff] at hnt
      obtain ⟨w, hw, hwt⟩ := hnt
      obtain ⟨r0, hr0, hs0⟩ := valid_nodeOK file hv (.value head.text) w hw
      rw [hwt] at hs0
      obtain ⟨r, hr, _⟩ := project_shape file (valid_listOK file hv) parts r0 _ target hs0 ht
      exact ⟨r, .value ((he.1 _ (value_ne_underscore file hv hw)).mp hlk) hw hr0 hr⟩
  | .number .., h => by cases h
  | .parts .., h => by cases h
  | .tag .., h => by cases h
  | .binary .., h => by cases h

/-- Values that fit a call's parameters are something, each. -/
theorem argsFit_prints (file : File) (hv : Valid file) (env : List (String × String))
    (envR : List (String × Result)) (he : EnvOK file env envR) :
    ∀ (params : List ParamDecl) (vs : List Value), ArgsFit file env params vs →
      ∃ rs, PrintsAll file envR vs rs
  | _, [], _ => ⟨[], .nil⟩
  | [], _ :: _, h => by cases h.1
  | p :: ps, v :: vs, h => by
    obtain ⟨hlen, hall⟩ := h
    obtain ⟨r, hr⟩ := argFits_prints file hv env envR he p.type.text v (hall (p, v) (by simp))
    obtain ⟨rs, hrs⟩ := argsFit_prints file hv env envR he ps vs
      ⟨by simpa using hlen, fun pa hpa => hall pa (by simp [hpa])⟩
    exact ⟨r :: rs, .cons hr hrs⟩

/-- Answers that each give a value of what their call's operation returns. -/
def AnswersOK (file : File) (answers : List Answer) : Prop :=
  ∀ ans ∈ answers, ∃ c o, file.contractNamed? ans.call.contract = some c ∧
    c.opNamed? ans.call.operation = some o ∧ HasShape file ans.result o.result.text

/-- Names that are all declared names have no `_` among them. -/
theorem lookup_underscore (env : List (String × String)) (h : ∀ e ∈ env, e.1 ≠ "_") :
    env.lookup "_" = none := by
  induction env with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    have hk : k ≠ "_" := h (k, v) (by simp)
    simp only [List.lookup_cons]
    have : ("_" == k) = false := by simpa using (Ne.symm hk)
    rw [this]; exact ih (fun e he => h e (by simp [he]))

/-- Valid steps, with values so far that match their types and no `_` among them,
run to what they return, or stop at a call that asks for a value no answer gives. -/
theorem body_runs (file : File) (hv : Valid file) (needs : List String) (result : String)
    (returnValue : Value) (answers : List Answer) (ha : AnswersOK file answers) :
    ∀ (steps : List Step) (env : List (String × String)) (envR : List (String × Result)),
    EnvOK file env envR → env.lookup "_" = none →
    ValidSteps file needs result returnValue env steps →
    (∃ lines r, RunsBody file answers returnValue result envR steps lines r) ∨
      ∃ c, StopsBody file answers envR steps c
  | [], env, envR, he, _, hs => by
    obtain ⟨r, her, _⟩ := fits_evaluates file hv env envR he hs (fun d _ => valid_nodeOK file hv d)
    exact .inl ⟨[], r, .nil her⟩
  | .bind name t value :: steps, env, envR, he, hu, hs => by
    obtain ⟨hname, _, _, _, hfit, hrest⟩ := hs
    obtain ⟨a, hea, hsa⟩ := fits_evaluates file hv env envR he hfit (fun d _ => valid_nodeOK file hv d)
    have hu' : ((name.text, t.text) :: env).lookup "_" = none := by
      have : ("_" == name.text) = false := by simpa using (ne_underscore hname).symm
      simp only [List.lookup_cons, this]; exact hu
    rcases body_runs file hv needs result returnValue answers ha steps _ _
      (envOK_cons file he name.text t.text a hsa) hu' hrest with ⟨lines, r, h⟩ | ⟨c, h⟩
    · exact .inl ⟨lines, r, .bind hea h⟩
    · exact .inr ⟨c, .bind hea h⟩
  | .call contract operation arguments :: steps, env, envR, he, hu, hs => by
    obtain ⟨hc, _, hcall, _, hrest⟩ := hs
    obtain ⟨cd, hcn⟩ := Option.isSome_iff_exists.mp hc
    simp only [CallFits, hcn] at hcall
    cases hon : cd.opNamed? operation.text with
    | none => rw [hon] at hcall; cases hcall
    | some o =>
      rw [hon] at hcall
      obtain ⟨rs, hrs⟩ := argsFit_prints file hv env envR he o.params arguments hcall
      rcases body_runs file hv needs result returnValue answers ha steps env envR he hu hrest with
        ⟨lines, r, h⟩ | ⟨c, h⟩
      · exact .inl ⟨_, r, .call hrs h⟩
      · exact .inr ⟨c, .call hrs h⟩
  | .ask name t contract operation arguments :: steps, env, envR, he, hu, hs => by
    obtain ⟨hname, _, _, hc, _, hcall, hask, hrest⟩ := hs
    obtain ⟨cd, hcn⟩ := Option.isSome_iff_exists.mp hc
    simp only [CallFits, hcn] at hcall
    simp only [AskFits, hcn] at hask
    cases hon : cd.opNamed? operation.text with
    | none => rw [hon] at hcall; cases hcall
    | some o =>
      rw [hon] at hcall hask
      obtain ⟨rs, hrs⟩ := argsFit_prints file hv env envR he o.params arguments hcall
      cases hf : answers.find? (·.call == (⟨contract.text, operation.text, rs.map Result.answerKey⟩ : Call)) with
      | none => exact .inr ⟨_, .unanswered hrs hf⟩
      | some ans =>
        have hmem : ans ∈ answers := List.mem_of_find?_eq_some hf
        have hcall' : ans.call = ⟨contract.text, operation.text, rs.map Result.answerKey⟩ := by
          simpa using List.find?_some hf
        obtain ⟨acall, a⟩ := ans
        simp only at hcall'
        subst hcall'
        obtain ⟨cd', o', hcn', hon', hsa⟩ := ha _ hmem
        simp only at hcn' hon' hsa
        rw [hcn] at hcn'; cases hcn'
        rw [hon] at hon'; cases hon'
        rw [hask] at hsa
        have hnext : ∀ env', EnvOK file env' ((name.text, a) :: envR) → env'.lookup "_" = none →
            ValidSteps file needs result returnValue env' steps →
            (∃ lines r, RunsBody file answers returnValue result envR
              (.ask name t contract operation arguments :: steps) lines r) ∨
            ∃ c, StopsBody file answers envR (.ask name t contract operation arguments :: steps) c := by
          intro env' he' hu' hrest'
          rcases body_runs file hv needs result returnValue answers ha steps env' _ he' hu' hrest' with
            ⟨lines, r, h⟩ | ⟨c, h⟩
          · exact .inl ⟨_, r, .ask hrs hf h⟩
          · exact .inr ⟨c, .answered hrs hf h⟩
        unfold askScope at hrest
        by_cases hn : name.text = "_"
        · rw [if_pos hn] at hrest
          refine hnext env ⟨fun m hm => ?_, fun m ty h => ?_⟩ hu hrest
          · have : (m == name.text) = false := by rw [hn]; simpa using hm
            simp only [List.lookup_cons, this]; exact he.1 m hm
          · have hm : m ≠ "_" := by rintro rfl; rw [hu] at h; cases h
            have : (m == name.text) = false := by rw [hn]; simpa using hm
            simp only [List.lookup_cons, this]; exact he.2 m ty h
        · rw [if_neg hn] at hrest
          have hu' : ((name.text, t.text) :: env).lookup "_" = none := by
            have : ("_" == name.text) = false := by simpa using (Ne.symm hn)
            simp only [List.lookup_cons, this]; exact hu
          exact hnext _ (envOK_cons file he name.text t.text a hsa) hu' hrest

/-- The values a valid test's answer gives a call are something. -/
theorem answerArgs_exist (file : File) (hv : Valid file) (env : List (String × String))
    (envR : List (String × Result)) (he : EnvOK file env envR) :
    ∀ (ps : List ParamDecl) (vs : List Value), ps.length = vs.length →
      (∀ pa ∈ ps.zip vs, AnswerArgFits file env pa.1.type.text pa.2) →
      ∃ rs, AnswerArgs file envR vs ps rs
  | [], [], _, _ => ⟨[], .nil⟩
  | p :: ps, v :: vs, hlen, hall => by
    obtain ⟨rs, hrs⟩ := answerArgs_exist file hv env envR he ps vs (by simpa using hlen)
      (fun pa hpa => hall pa (by simp [hpa]))
    rcases hall (p, v) (by simp) with ⟨hany, harg⟩ | ⟨hnot, hfit⟩
    · obtain ⟨r, hr⟩ := argFits_prints file hv env envR he _ v harg
      exact ⟨r :: rs, .any hany hr hrs⟩
    · obtain ⟨r, hr, _⟩ := fits_evaluates file hv env envR he hfit (fun d _ => valid_nodeOK file hv d)
      exact ⟨r :: rs, .typed hnot hr hrs⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- A valid test's lines, before its call, with answers that each give a value of
what their operation returns, run, or stop at a call no answer gives a value for. -/
theorem testLines_run (file : File) (hv : Valid file) :
    ∀ (lines : List TestLine) (answers : List Answer) (env : List (String × String))
      (envR : List (String × Result)) (ran : Bool),
    AnswersOK file answers → EnvOK file env envR → ValidTestLines file env ran lines → ran = false →
    (∃ out, RunsTestLines file answers envR lines out) ∨ ∃ c, StopsTestLines file answers envR lines c
  | [], _, _, _, ran, _, _, hl, hr => by
    simp only [ValidTestLines] at hl; rw [hl] at hr; cases hr
  | .bind name t value :: lines, answers, env, envR, ran, ha, he, hl, hr => by
    obtain ⟨_, _, _, _, hfit, hrest⟩ := hl
    obtain ⟨a, hea, hsa⟩ := fits_evaluates file hv env envR he hfit (fun d _ => valid_nodeOK file hv d)
    rcases testLines_run file hv lines answers _ _ ran ha (envOK_cons file he _ _ a hsa) hrest hr with
      ⟨out, h⟩ | ⟨c, h⟩
    · exact .inl ⟨out, .bind hea h⟩
    · exact .inr ⟨c, .bind hea h⟩
  | .run fn arguments :: lines, answers, env, envR, ran, ha, he, hl, _ => by
    obtain ⟨_, ⟨f, hf, _, hargs⟩, _⟩ := hl
    obtain ⟨rs, hev, hsh⟩ := fitsArgs_evaluates file hv env envR he hargs
      (fun d _ => valid_nodeOK file hv d)
    have hfm : f ∈ file.fns := List.mem_of_find?_eq_some hf
    obtain ⟨_, _, _, _, _, hps, _, _, _, _, _, _, _, hsteps⟩ := hv.2.2.2.2.2.2.2.2.1 f hfm
    have hu : f.scope.lookup "_" = none := by
      apply lookup_underscore
      intro e he
      simp only [FnDecl.scope, List.mem_map] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact ne_underscore (hps p hp).1
    rcases body_runs file hv _ _ _ answers ha f.steps f.scope _ (envOK_bind file f.params rs hsh) hu
      hsteps with ⟨calls, r, h⟩ | ⟨c, h⟩
    · exact .inl ⟨_, .run hf hev h⟩
    · exact .inr ⟨c, .run hf hev h⟩
  | .answer contract operation arguments value :: lines, answers, env, envR, ran, ha, he, hl, hr => by
    obtain ⟨_, ⟨cd, o, hcn, hon, _, hlen, hargs, hval⟩, hrest⟩ := hl
    obtain ⟨rs, hrs⟩ := answerArgs_exist file hv env envR he o.params arguments hlen hargs
    obtain ⟨a, hea, hsa⟩ := fits_evaluates file hv env envR he hval (fun d _ => valid_nodeOK file hv d)
    have ha' : AnswersOK file (answers ++ [⟨⟨contract.text, operation.text, rs.map Result.answerKey⟩, a⟩]) := by
      intro ans hm
      rcases List.mem_append.mp hm with h | h
      · exact ha ans h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨cd, o, hcn, hon, hsa⟩
    rcases testLines_run file hv lines _ env envR ran ha' he hrest hr with ⟨out, h⟩ | ⟨c, h⟩
    · exact .inl ⟨out, .answer hcn hon hrs hea h⟩
    · exact .inr ⟨c, .answer hcn hon hrs hea h⟩

-- #region valid-tests-run
/-- Every test of a valid file runs: it records its call and what the entry point
returns, or it stops at a call that asks for a value its answers do not give (X4,
which the checker finds by running it). -/
theorem valid_tests_run (file : File) (hv : Valid file) :
    ∀ t ∈ file.tests, (∃ out, RunsTest file t out) ∨ ∃ c, StopsTest file t c := by
  intro t ht
  obtain ⟨_, hl⟩ := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
  exact testLines_run file hv t.lines [] [] [] false (fun _ h => by simp at h)
    ⟨fun _ _ => by simp, fun _ _ h => by simp at h⟩ hl rfl
-- #endregion valid-tests-run
-- #endregion evaluates-proof

end Buttermilk
