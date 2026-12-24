import Buttermilk.Type
import Buttermilk.Division

/-!
# Value declarations

A value declaration as the parser reads it (notebook: reference/values):

```
let room: Celsius = 25
let origin: Point = (x = 0, y = 0)
let s: Shape = circle(radius = 5)
let total: Meters = a + p.x - 1
```

A value is written with no type of its own; it takes its type from the declaration.
-/

namespace Buttermilk

-- #region value
/-- An operation a type can declare (notebook: reference/operations). -/
inductive Op where
  /-- `+` -/
  | plus
  /-- `-` -/
  | minus
  | divide
  /-- `*` -/
  | times
  /-- `==`, equality in a predicate. -/
  | equal
  /-- `!=`, inequality in a predicate. -/
  | notEqual
  | less
  | lessEqual
  | greater
  | greaterEqual
  /-- `count`: how many items a list holds (notebook: reference/lists). -/
  | count
  /-- `first`: a one-or-more list's first item. -/
  | first
  /-- `append`: add an item at the end of a list. -/
  | append
  deriving DecidableEq, Repr

/-- How an operation is written. -/
def Op.symbol : Op → String
  | .plus => "+"
  | .minus => "-"
  | .divide => "/"
  | .times => "*"
  | .equal => "=="
  | .notEqual => "!="
  | .less => "<"
  | .lessEqual => "<="
  | .greater => ">"
  | .greaterEqual => ">="
  | .count => "count"
  | .first => "first"
  | .append => "append"

/-- Whether an operation is a list's: `count` or `first`. -/
def Op.onList : Op → Bool
  | .count | .first | .append => true
  | _ => false

/-- The list operations still made available through an `op` declaration. -/
def Op.grantedOnList : Op → Bool
  | .count | .first => true
  | _ => false

/-- Text comparisons use exact equality. -/
def Op.isEquality : Op → Bool
  | .equal | .notEqual => true
  | _ => false

/-- Signed integer comparisons use the stored numbers' order. -/
def Op.isOrdering : Op → Bool
  | .less | .lessEqual | .greater | .greaterEqual => true
  | _ => false

/-- Whether an operation compares two values in a predicate. -/
def Op.isComparison (op : Op) : Bool := op.isEquality || op.isOrdering

/-- A primitive arithmetic result. Long arithmetic uses signed 64-bit wraparound. -/
def wrapInteger (wide : Bool) (value : Int) : Int :=
  if wide then (Int64.ofInt value).toInt else value

@[simp] theorem wrapInteger_false (value : Int) : wrapInteger false value = value := rfl

def Op.arithmetic (op : Op) (wide : Bool) (a b : Int) : Int :=
  match op with
  | .plus => wrapInteger wide (a + b)
  | .minus => wrapInteger wide (a - b)
  | .divide =>
    let quotient := (integerQuotient a b).getD 0
    if wide then wrapInteger true quotient else (Int32.ofInt quotient).toInt
  | .times => if wide then wrapInteger true (a * b) else (Int32.ofInt (a * b)).toInt
  | _ => wrapInteger wide a

/-- An arithmetic evaluation has a result unless it divides by zero. -/
def Op.canEvaluate (op : Op) (divisor : Int) : Bool :=
  op != .divide || divisor != 0

/-- An operation as written, and where. -/
structure OpSym where
  op : Op
  position : Position
  /-- Whether parentheses are around it, `(a + b)`, or around the joined condition it
  tests, `(a < b or b < c)`. They change what it is an operand
  of, which the tree already says, so only the layout reads this. -/
  grouped : Bool := false
  deriving DecidableEq, Repr

/-- A step in a function body or a match arm. -/
inductive StepOf (α : Type) where
  /-- Declare a local value. -/
  | bind (name : Name) (type : Name) (value : α)
  /-- Call a platform operation. -/
  | call (contract : Name) (operation : Name) (arguments : List α)
  /-- Bind the answer to a platform call. -/
  | ask (name : Name) (type : Name) (contract : Name) (operation : Name) (arguments : List α)
  deriving Repr

/-- A tag and the expression it selects. A block keeps its steps, even if empty. -/
structure MatchArm (α : Type) where
  tag : Name
  steps : Option (List (StepOf α))
  result : α
  deriving Repr

/-- A conditional branch. A braced branch keeps its steps, even when empty.
A chained `else if` is an expression without a second pair of braces. -/
structure ConditionalBranch (α : Type) where
  steps : Option (List (StepOf α))
  result : α
  deriving Repr

/-- A value, as written. -/
inductive Value where
  /-- A number: `25`. -/
  | number (text : String) (position : Position)
  | decimal (text : String) (position : Position)
  /-- Text, `"hello"`: what it holds, its escapes read, and where its quote is. -/
  | text (text : String) (position : Position)
  /-- Named parts, `(x = 0, y = 0)`, and where `(` is. -/
  | parts (parts : List (Name × Value)) (position : Position)
  /-- A tag, alone, `on`, or with its parts, `circle(radius = 5)`. -/
  | tag (tag : Name) (parts : List (Name × Value))
  /-- A name, `a`, or a part of one, `p.x` or `line.start.x`. A name alone may also
  be a tag, such as `on`, when the type has a choice of that tag. -/
  | path (name : Name) (parts : List Name)
  /-- A sum or difference, `a + b` or `a - b`. -/
  | binary (op : OpSym) (left right : Value)
  /-- A call of a function, `echo(request.body)`: one value for each parameter. -/
  | call (fn : Name) (arguments : List Value)
  /-- A list, `["Ada", "Bo"]` or `[]`, and where `[` is. -/
  | range (start upper : Value) (position : Position)
  | list (items : List Value) (position : Position)
  /-- A call of a type's function on a value, `price.doubled()` or
  `price.withTip(50)`: the value it is called on, the function's name, its values,
  and the value's type, which the reader leaves empty and `File.resolve` fills
  (notebook: reference/functions#a-type-s-functions). -/
  | listAppend (target item : Value) (methodName : Name) (receiver : String)
  | method (target : Value) (fn : Name) (arguments : List Value) (receiver : String)
  | forValue (item : Name) (collection : Value) (collectionType : String)
      (accumulator : Name) (initial : Value) (body : ConditionalBranch Value) (position : Position)
  /-- A match on a name, or on the parts a name follows, `match task.state { … }`. Where
  a function can run it, `File.resolve` binds those parts to a local value and matches
  that name, so only a match on a name has a meaning and a lowering of its own
  (notebook: reference/match#matching-on-a-part). -/
  | matchValue (subject : Name) (parts : List Name) (arms : List (MatchArm Value)) (position : Position)
  /-- A direct call as a match subject. Resolution binds its result at the match site. -/
  | matchCall (fn : Name) (arguments : List Value) (arms : List (MatchArm Value)) (position : Position)
  | ifValue (operator : OpSym) (left right : Value) (operandType : String)
      (yes no : ConditionalBranch Value) (position : Position)
  /-- A conversion, `Minute(minute / length * length)`: the type it gives, and one
  value of that type's primitive (notebook: reference/conversions). -/
  | convert (type : Name) (value : Value)
  deriving Repr

/-- A condition of an `if`: a comparison, or several joined by `and` and `or`, each
at its word (notebook: reference/operations#and-and-or). -/
inductive IfCondition where
  | compare (op : OpSym) (left right : Value)
  | both (left right : IfCondition) (position : Position)
  | either (left right : IfCondition) (position : Position)
  /-- A joined condition in parentheses, and where `(` is. -/
  | group (inner : IfCondition) (position : Position)
  deriving Repr

/-- The type of a joined condition's value: the primitive `int`, which no value a
program writes has. It marks the `if`s that stand for one. -/
def joinedType : String := "int"

mutual
/-- An `if` on a condition. On a joined condition it asks whether the condition's
value, `1` or `0`, is more than `0`, so each branch stays written once. -/
def IfCondition.choose (yes no : ConditionalBranch Value) (position : Position) : IfCondition → Value
  | .compare op left right => .ifValue op left right "" yes no position
  | .both a b at_ =>
    .ifValue { op := .greater, position := at_ } (a.choose ⟨none, b.value⟩ ⟨none, .number "0" at_⟩ at_)
      (.number "0" at_) joinedType yes no position
  | .either a b at_ =>
    .ifValue { op := .greater, position := at_ } (a.choose ⟨none, .number "1" at_⟩ ⟨none, b.value⟩ at_)
      (.number "0" at_) joinedType yes no position
  | .group inner at_ =>
    .ifValue { op := .greater, position := at_, grouped := true } inner.value
      (.number "0" at_) joinedType yes no position

/-- A condition as a number: `1` when it holds and `0` when it fails. The right side
of `and` runs only when the left holds, and of `or` only when it fails. -/
def IfCondition.value : IfCondition → Value
  | .compare op left right =>
    .ifValue op left right "" ⟨none, .number "1" op.position⟩ ⟨none, .number "0" op.position⟩ op.position
  | .both a b at_ => a.choose ⟨none, b.value⟩ ⟨none, .number "0" at_⟩ at_
  | .either a b at_ => a.choose ⟨none, .number "1" at_⟩ ⟨none, b.value⟩ at_
  | .group inner at_ =>
    .ifValue { op := .greater, position := at_, grouped := true } inner.value
      (.number "0" at_) joinedType ⟨none, .number "1" at_⟩ ⟨none, .number "0" at_⟩ at_
end

/-- Where a value starts. -/
def Value.position : Value → Position
  | .decimal _ position => position
  | .number _ position => position
  | .text _ position => position
  | .parts _ position => position
  | .tag name _ => name.position
  | .path name _ => name.position
  | .binary _ left _ => left.position
  | .call fn _ => fn.position
  | .range _ _ position => position
  | .list _ position => position
  | .method target _ _ _ | .listAppend target _ _ _ => target.position
  | .forValue _ _ _ _ _ _ position => position
  | .matchValue _ _ _ position | .matchCall _ _ _ position => position
  | .ifValue _ _ _ _ _ _ position => position
  | .convert type _ => type.position

/-- A value declaration, `let name: Type = value`, as written. -/
structure ValueDecl where
  name : Name
  type : Name
  value : Value
  deriving Repr

/-- What an `op` line declares. -/
inductive OpForm where
  /-- The short form, `op Meters: +, -`: the primitive's own operations. -/
  | short (ops : List OpSym)
  /-- The defined form, `op Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)`: one
  operation, its two parameters, and its result. -/
  | defined (op : OpSym) (left right : Name) (body : Value)
  deriving Repr

/-- An operation declaration, `op Type: …`, as written. -/
structure OpDecl where
  type : Name
  form : OpForm
  deriving Repr

/-- The operations an `op` line declares, in order. -/
def OpDecl.symbols (d : OpDecl) : List OpSym :=
  match d.form with
  | .short ops => ops
  | .defined op _ _ _ => [op]
/-- A parameter of a contract's operation, `value: any`. -/
structure ParamDecl where
  name : Name
  /-- `any`, or a declared type. -/
  type : Name
  deriving Repr

/-- A comparison used only in a function specification. -/
inductive Comparison where
  | gt
  | ge
  | lt
  | le
  | eq
  | ne
  deriving DecidableEq, Repr

/-- What a guarantee says or when it applies: comparisons of two expressions, joined
by `and` and `or`, `and` binding tighter: `result == showNew or result == updateShown`. -/
inductive Condition where
  | compare (left : Value) (comparison : Comparison) (right : Value)
  | both (left right : Condition)
  | either (left right : Condition)
  deriving Repr

/-- A condition's comparisons, in the order they are written. -/
def Condition.comparisons : Condition → List (Value × Comparison × Value)
  | .compare l c r => [(l, c, r)]
  | .both a b | .either a b => a.comparisons ++ b.comparisons

/-- A condition with each value changed by `g`. -/
def Condition.mapValues (g : Value → Value) : Condition → Condition
  | .compare l c r => .compare (g l) c (g r)
  | .both a b => .both (a.mapValues g) (b.mapValues g)
  | .either a b => .either (a.mapValues g) (b.mapValues g)

/-- What a platform's operation promises: a condition that holds once the operation
has run, read through its platform's queries, `promises current(path) ==
showing(outcome)`. Buttermilk checks it against the implementation (notebook:
reference/promises). -/
structure Promise where
  holds : Condition
  /-- Where `promises` is, for diagnostics. -/
  keyword : Position
  deriving Repr

/-- What a platform's operation assumes of the world, which nothing can check: a
sentence a reviewer verifies in its implementation, `assumes "macOS replaces a
delivered notification that has the same identifier"`. -/
structure Assumption where
  text : String
  /-- Where `assumes` is, for diagnostics. -/
  keyword : Position
  deriving Repr

/-- The name of the call that stands for a copy, `(m with day = 12)` (Copy). It is a
keyword, so no function has it. -/
def copyName : String := "with"

/-- An operation of a contract, `fn print(value: any): unit`: no body; what it
promises, then what it assumes. -/
structure ContractOpDecl where
  name : Name
  params : List ParamDecl
  result : Name
  promises : List Promise := []
  assumes : List Assumption := []
  deriving Repr

/-- A contract, `contract Console { fn print(value: any): unit }`, as written
(notebook: reference/contracts). -/
structure ContractDecl where
  name : Name
  ops : List ContractOpDecl
  deriving Repr

/-- The contract's operation of this name, if any. -/
def ContractDecl.opNamed? (c : ContractDecl) (name : String) : Option ContractOpDecl :=
  c.ops.find? (·.name.text == name)

/-- One step of a function body or match arm, run in order. -/
abbrev Step := StepOf Value

/-- Whether a step asks a platform for a value. -/
def Step.asks : Step → Bool
  | .ask .. => true
  | _ => false

/-- The contract a step calls, if it is a call. -/
def Step.contract? : Step → Option String
  | .call contract _ _ => some contract.text
  | .ask _ _ contract _ _ => some contract.text
  | .bind .. => none

/-- Add or subtract a signed literal in a mathematical clause expression. -/
structure ClauseOffset where
  subtract : Bool
  amount : Name
  deriving Repr

/-- The second operand of a field sum. -/
inductive FieldAddend where
  | literal (name : Name)
  | parameter (name : Name)
  deriving Repr

def FieldAddend.written : FieldAddend → Name
  | .literal name | .parameter name => name

def FieldAddend.mapPosition (f : Position → Position) : FieldAddend → FieldAddend
  | .literal n => .literal { n with position := f n.position }
  | .parameter n => .parameter { n with position := f n.position }

@[simp] theorem FieldAddend.mapPosition_comp (g h : Position → Position) (a : FieldAddend) :
    (a.mapPosition g).mapPosition h = a.mapPosition (h ∘ g) := by
  cases a <;> rfl

/-- A clause keeps its literal spelling and both operand positions for diagnostics. -/
structure Predicate where
  subject : Name
  comparison : Comparison
  literal : String
  position : Position
  offsets : List ClauseOffset := []
  parameter : Option Name := none
  fields : Option (Name × Name) := none
  addend : Option FieldAddend := none
  sumField : Option Name := none
  /-- A clause on a field of its subject compared with a literal,
  `requires square.side >= 0` or `ensures result.side >= 1`. -/
  field : Option Name := none
  fieldTail : List Name := []
  fieldLiteral : Option Value := none
  /-- The part of the subject that an internal, checked relational fact compares. -/
  subjectPath : List Name := []
  /-- The signed shift on the right of an internal, checked relational fact. -/
  relationShift : Int := 0
  deriving Repr

/-- The list whose every item a guarantee is about: `for row in plan.rows` (notebook:
reference/verification, A guarantee for every item). -/
structure ClaimEach where
  /-- The name the guarantee gives each item. -/
  item : Name
  /-- The list, a path: `plan.rows`. -/
  collection : Value
  deriving Repr

/-- A guarantee written as comparisons of expressions, `ensures result == minute
/ length * length`, perhaps only `when` a condition holds, or one `for` each item of
a list (notebook: reference/verification, Contracts as expressions). Its arithmetic is
mathematical; `result` is what the function returns. -/
structure Claim where
  /-- What the function guarantees of its result. -/
  holds : Condition
  /-- The condition after `when`: the guarantee is owed only on inputs where it holds. -/
  given : Option Condition := none
  /-- After `for`: the guarantee holds for every item of this list. -/
  each : Option ClaimEach := none
  /-- Where `ensures` is, for diagnostics. -/
  keyword : Position
  /-- The clause form it was written in, when it was one: kept for its layout. -/
  form : Option Predicate := none
  deriving Repr

/-- A function, `fn echo(body: Body): Response { steps; return value }`, or an entry
point, `entry fn main(): ExitCode needs { Console } { … }`, as written (notebook:
reference/functions). -/
structure FnDecl where
  /-- Whether it is an entry point, called from outside Buttermilk. -/
  entry : Bool
  /-- The function's name. A type's function, `fn (money: Money) doubled()`, is
  named with its type, `Money.doubled`, at where `doubled` is. -/
  name : Name
  /-- Its parameters, in order. -/
  params : List ParamDecl
  /-- Its result type. -/
  result : Name
  /-- The contracts it needs. -/
  needs : List Name
  /-- Its steps, in order. -/
  steps : List Step
  /-- What it returns. -/
  returnValue : Value
  /-- Whether it is a type's function, its first parameter the value it is called
  on, written before its name: `fn (money: Money) doubled()`. -/
  method : Bool := false
  /-- Relations between parameters. The optional field belongs to the right parameter. -/
  relations : List Predicate := []
  pre : List Predicate := []
  post : List Predicate := []
  /-- Guarantees written as expressions, after the other guarantees. -/
  claims : List Claim := []
  /-- The types it unwraps, `unwraps Minute, SlotLength` (notebook: reference/conversions). -/
  unwraps : List Name := []
  deriving Repr

/-- A line of a test (notebook: reference/tests): a value of its own, or its call to
an entry point. -/
inductive TestLine where
  /-- `let name: Type = value`. -/
  | bind (name : Name) (type : Name) (value : Value)
  /-- `handle(values)`: a call to an entry point, which the test runs. -/
  | run (fn : Name) (arguments : List Value)
  /-- `Users.find(7) returns value`: what a call to an operation answers in the test. -/
  | answer (contract : Name) (operation : Name) (arguments : List Value) (value : Value)
  deriving Repr

/-- A test, `test name { lines }`: it gives an entry point its values, once. -/
structure TestDecl where
  /-- The test's name. -/
  name : Name
  /-- Its lines, in order: `let`s, then one call to an entry point. -/
  lines : List TestLine
  deriving Repr
-- #endregion value

end Buttermilk
