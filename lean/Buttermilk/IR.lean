import Buttermilk.Eval
import Buttermilk.Promises

/-!
# The intermediate representation

What the language hands to its targets (notebook: targets/ir): a checked file with
everything explicit. Every value carries its type; every name says what it refers
to; every `+` says whose operation it is and whether it is the primitive's own;
top-level values come in dependency order; contracts are declared with their
operations. The IR keeps Buttermilk's names, and each target renames what
clashes in its own language.

`lower` turns a valid file into its IR, `RunsTestIR` says what running one of the
IR's tests does, and `lower_preserves_test` proves that the two runs agree.
-/

namespace Buttermilk.IR

open Buttermilk

-- #region ir
/-- Where a declaration or step starts in the `.bm` file. -/
structure At where
  line : Nat
  column : Nat
  deriving DecidableEq, Repr

/-- What a name refers to. -/
inductive RefKind where
  /-- A top-level value. -/
  | value
  /-- A value `main` declares. -/
  | local
  /-- A parameter of a defined operation. -/
  | param
  deriving DecidableEq, Repr

/-- Whose operation a `+` or `-` is. -/
inductive OpKind where
  /-- The primitive's own, from the short form. -/
  | primitive
  /-- The type's defined operation. -/
  | defined
  deriving DecidableEq, Repr

/-- A value, with everything explicit. Each carries its type. -/
inductive Expr where
  /-- A number of this type. -/
  | number (n : Int) (type : String)
  /-- Text of this type. -/
  | decimal (bits : UInt64) (type : String)
  | text (s : String) (type : String)
  /-- Named parts of a type with parts. -/
  | parts (type : String) (fields : List (String × Expr))
  /-- A tag of a type with choices, and its parts. -/
  | tag (type : String) (tag : String) (fields : List (String × Expr))
  /-- A name, and what it refers to. -/
  | ref (kind : RefKind) (name : String) (type : String)
  /-- A part of a value. -/
  | part (base : Expr) (name : String) (type : String)
  /-- An operation of a type: `left + right`. -/
  | call (type : String) (op : Op) (kind : OpKind) (left right : Expr)
  /-- A predicate, used as the subject of a lowered conditional. -/
  | comparison (operator : Op) (left right : Expr)
  /-- A call of a function: one value for each parameter. -/
  | apply (fn : String) (arguments : List Expr) (type : String)
  | range (type : String) (at_ : At) (start upper : Expr)
  | listAppend (type : String) (items item : Expr)
  /-- A list of this type, its items in order. -/
  | list (type : String) (items : List Expr)
  /-- A conversion: a number of the type's primitive, given the named `type`. Inside
  it, a name, part, call or conversion of a named type is read as the number it is
  stored as, and arithmetic has the primitive as its type (notebook:
  reference/conversions). The verifier proved it in range (K8), so neither the IR
  nor a target checks it. -/
  | convert (type : String) (value : Expr)
  deriving Repr

/-- What a type is stored as. -/
inductive TypeBody where
  | stored (primitive : String)
  | parts (parts : List (String × String))
  | choices (choices : List (String × List (String × String)))
  | range (item : String)
  /-- A list: its item type, and whether it holds one or more. -/
  | list (item : String) (nonEmpty : Bool)
  deriving Repr

/-- A type declaration: one of the file's, or one built into the language, which
has no position. -/
structure TypeDecl where
  name : String
  builtin : Bool
  at_ : Option At
  body : TypeBody
  /-- For a platform type, its direction: `in`, `out` or `in out`. -/
  platform : Option String := none
  /-- For a type with a range, its first value and the value just after its last. -/
  limits : Option (Int × Int) := none
  deriving Repr

/-- The internal choice that the conditional lowering passes to an IR selection.
The underscore reserves its name from source declarations. -/
def conditionType : TypeDecl :=
  { name := "BmCondition_", builtin := true, at_ := none, body := .choices [("holds", []), ("fails", [])] }

def conditionTag (operator : Op) (left right : Result) : String :=
  if operator.test left right then "holds" else "fails"

/-- What an operation does: the primitive's own, or a result from two parameters. -/
inductive OpBody where
  | primitive
  | defined (left right : String) (body : Expr)
  deriving Repr

/-- An operation a type declares. -/
structure OpDecl where
  type : String
  op : Op
  at_ : At
  body : OpBody
  deriving Repr

/-- A top-level value. -/
structure ValueDecl where
  name : String
  type : String
  at_ : At
  value : Expr
  deriving Repr

/-- A parameter of a contract's operation: its type is `any` or a declared type. -/
structure Param where
  name : String
  type : String
  deriving Repr

/-- A value a promise reads (notebook: reference/promises): an operation's
parameter and the parts it follows, what a query of its platform answers, a tag of a
type with its parts, a number or text. -/
inductive PromiseTerm where
  | param (name : String) (parts : List String)
  | query (operation : String) (arguments : List PromiseTerm)
  | tag (tag : String) (type : String) (parts : List (String × PromiseTerm))
  | number (text : String)
  | text (value : String)
  deriving Repr

/-- What a promise says: comparisons of terms, joined by `and` and `or`. -/
inductive PromiseCondition where
  | compare (comparison : String) (left right : PromiseTerm)
  | both (left right : PromiseCondition)
  | either (left right : PromiseCondition)
  deriving Repr

/-- An operation of a contract, with what it promises, checked against its
implementation, and what it assumes, which a reviewer verifies. -/
structure ContractOp where
  name : String
  params : List Param
  returns : String
  promises : List PromiseCondition := []
  assumes : List String := []
  deriving Repr

/-- A contract, with its operations (notebook: reference/contracts). -/
structure Contract where
  name : String
  operations : List ContractOp
  deriving Repr

/-- One of `main`'s steps. -/
inductive Step where
  /-- A value of `main`'s own. -/
  | bind (name : String) (type : String) (at_ : At) (value : Expr)
  /-- A call to a contract's operation, with one value for each parameter. -/
  | call (contract : String) (operation : String) (at_ : At) (arguments : List Expr)
  /-- A value the function declares, what a call to an operation answers. -/
  | ask (name : String) (type : String) (at_ : At) (contract : String) (operation : String)
      (arguments : List Expr)
  /-- Bind the value from the arm selected by the subject's tag. Each arm has
  its own steps followed by its result expression. -/
  | select (name : String) (type : String) (at_ : At) (subject : Expr)
      (arms : List (String × (List Step × Expr)))
  /-- Evaluate a collection and initial accumulator, then fold the body over the items. -/
  | fold (name type : String) (at_ : At) (collection : Expr) (item itemType accumulator : String)
      (initial : Expr) (body : List Step) (stepValue : Expr)
  deriving Repr

/-- One of a test's lines before its call: a value of its own, or the answer to a
call. -/
inductive TestStep where
  | bind (name : String) (type : String) (at_ : At) (value : Expr)
  | answer (contract : String) (operation : String) (at_ : At) (arguments : List Expr) (value : Expr)
  deriving Repr

/-- A function, with its parameters and their types; an entry point, with what it
needs, or not. Its steps, then what it returns, seeing its parameters and the
values it declares. -/
structure Function where
  /-- Its name; a type's function's is `Money.doubled`, and it is called as any
  function is, with the value it is called on first. -/
  name : String
  entry : Bool
  at_ : At
  params : List (String × String)
  result : String
  needs : List String
  steps : List Step
  returnValue : Expr
  /-- Whether it is a type's function: its first parameter is the value it belongs
  to, which targets write as a method. -/
  method : Bool := false
  deriving Repr

/-- A test (notebook: reference/tests): its values, then the call to an entry point
it runs. -/
structure Test where
  name : String
  at_ : At
  steps : List TestStep
  call : Expr
  deriving Repr

/-- A program, as the IR gives it. -/
structure Program where
  version : String := "0.0.0"
  /-- The name of the file it was lowered from, such as `points.bm`. -/
  source : String
  types : List TypeDecl
  operations : List OpDecl
  contracts : List Contract
  values : List ValueDecl
  /-- Every function the file declares, entry points and `main` included. -/
  functions : List Function
  /-- The file's tests, which targets do not write; the check runs them. -/
  tests : List Test := []
  deriving Repr

-- #endregion ir

/-- Whether a type has signed 64-bit storage in the target program. -/
def Program.isLong (p : Program) (name : String) : Bool :=
  name == "long" || p.types.any fun t => t.name == name && match t.body with
    | .stored "long" => true
    | _ => false

-- #region lower
/-- Where a name starts. -/
def atOf (p : Position) : At := ⟨p.line, p.column⟩

/-- A comparison as the IR writes it. -/
def comparisonText : Comparison → String
  | .gt => ">" | .ge => ">=" | .lt => "<" | .le => "<=" | .eq => "==" | .ne => "!="

mutual
/-- A value a promise reads, in the IR; `other` the type it is compared with, which a
tag is a choice of. -/
def lowerPromiseTerm (file : File) (c : ContractDecl) (o : ContractOpDecl) (other : Option String) :
    Value → PromiseTerm
  | .number text _ => .number text
  | .text value _ => .text value
  | .path head parts =>
    if o.params.any (·.name.text == head.text) then .param head.text (parts.map (·.text))
    else .tag head.text (other.getD "") []
  | .call fn args => .query fn.text (lowerPromiseArgs file c o args)
  | .tag tag fields =>
    let type := other.getD ""
    let partTypes := ((choiceOf? file type tag.text).map fun ch => ch.parts.map (·.type.text)).getD []
    .tag tag.text type (lowerPromiseFields file c o partTypes fields)
  | _ => .number "0"
termination_by v => sizeOf v

def lowerPromiseArgs (file : File) (c : ContractDecl) (o : ContractOpDecl) : List Value → List PromiseTerm
  | [] => []
  | a :: rest => lowerPromiseTerm file c o none a :: lowerPromiseArgs file c o rest
termination_by args => sizeOf args

def lowerPromiseFields (file : File) (c : ContractDecl) (o : ContractOpDecl) (types : List String) :
    List (Name × Value) → List (String × PromiseTerm)
  | [] => []
  | (n, v) :: rest =>
    (n.text, lowerPromiseTerm file c o types.head? v) :: lowerPromiseFields file c o types.tail rest
termination_by fields => sizeOf fields
end

/-- A promise's condition, in the IR. -/
def lowerPromise (file : File) (c : ContractDecl) (o : ContractOpDecl) : Condition → PromiseCondition
  | .compare l cmp r =>
    .compare (comparisonText cmp)
      (lowerPromiseTerm file c o (Verification.promiseSideType file c o r) l)
      (lowerPromiseTerm file c o (Verification.promiseSideType file c o l) r)
  | .both a b => .both (lowerPromise file c o a) (lowerPromise file c o b)
  | .either a b => .either (lowerPromise file c o a) (lowerPromise file c o b)

/-- A contract in the IR. -/
def lowerContract (file : File) (c : ContractDecl) : Contract :=
  { name := c.name.text,
    operations := c.ops.map fun o =>
      { name := o.name.text, params := o.params.map fun p => { name := p.name.text, type := p.type.text },
        returns := o.result.text,
        promises := o.promises.map fun p => lowerPromise file c o p.holds
        assumes := o.assumes.map (·.text) } }

/-- A name followed through parts, from a base value of a type. -/
def lowerParts (file : File) : Expr → String → List Name → Expr
  | e, _, [] => e
  | e, type, part :: parts =>
    let partType := ((followParts file type [part]).getD "")
    lowerParts file (.part e part.text partType) partType parts

/-- Whether a type is stored as a primitive. -/
def isStored (file : File) (type : String) : Bool :=
  match file.typeNamed? type with
  | some { body := .stored _, .. } => true
  | _ => false

/-- What a call of a function gives: its result type, or the type its place expects
when no function has the name. In a valid file the two agree, except inside a
conversion, where the place expects the primitive (notebook: reference/conversions). -/
def callType (file : File) (fn type : String) : String :=
  ((file.fnNamed? fn).map (·.result.text)).getD type

/-- How a type's operation runs: as the primitive's, or as a defined `op` line
says. A type with neither, the primitive itself inside a conversion, takes the
primitive's (notebook: reference/conversions). -/
def opKind (file : File) (type : String) (op : Op) : OpKind :=
  if isStored file type then .primitive
  else if (file.definedOp? type op).isSome then .defined else .primitive

/-- Every name in scope a local: a value `main` declares. -/
def allLocal : String → RefKind := fun _ => .local

/-- Every name in scope a parameter, of an operation. -/
def allParam : String → RefKind := fun _ => .param

/-- A function's scope: its parameters, then the values it declares. -/
def fnKind (params : List String) : String → RefKind :=
  fun n => if params.contains n then .param else .local

/-- A name in scope, of the kind `kind` gives it, or else a top-level value, then its
parts. -/
def lowerName (file : File) (kind : String → RefKind) (names : List (String × String)) (head : Name)
    (parts : List Name) : Expr :=
  match names.lookup head.text with
  | some type => lowerParts file (.ref (kind head.text) head.text type) type parts
  | none =>
    let type := ((file.values.find? (·.name.text == head.text)).map (·.type.text)).getD ""
    lowerParts file (.ref .value head.text type) type parts

mutual
/-- A value written where a `type` is expected, with `names` the locals or parameters
in scope, which are of this `kind`. -/
def lowerValue (file : File) (kind : String → RefKind) (names : List (String × String)) :
    Value → String → Expr
  | .number text _, type => .number text.toInt! type
  | .decimal s _, type => .decimal (decimalBits s) type
  | .text s _, type => .text s type
  | .parts fields _, type => .parts type (lowerFields file kind names fields (file.partTypes type))
  | .tag tg fields, type =>
    .tag type tg.text (lowerFields file kind names fields (file.choicePartTypes type tg.text))
  | .path head parts, type =>
    if parts.isEmpty && (choiceOf? file type head.text).isSome then .tag type head.text []
    else lowerName file kind names head parts
  | .binary sym left right, type =>
    .call type sym.op (opKind file type sym.op)
      (lowerValue file kind names left type) (lowerValue file kind names right type)
  | .call fn arguments, type =>
    .apply fn.text (lowerArgs file kind names arguments (file.paramTypes fn.text)) (callType file fn.text type)
  | .range start upper position, type =>
    let item := (file.rangeItem? type).getD ""
    .range type (atOf position) (lowerValue file kind names start item) (lowerValue file kind names upper item)
  | .list items _, type =>
    .list type (lowerArgs file kind names items (items.map fun _ => (file.listItem? type).getD ""))
  | .listAppend target item _ receiver, type =>
    .listAppend type (lowerValue file kind names target receiver)
      (lowerValue file kind names item ((file.listItem? receiver).getD ""))
  | .method target fn arguments receiver, type =>
    .apply (methodKey receiver fn.text)
      (lowerValue file kind names target receiver ::
        lowerArgs file kind names arguments ((file.paramTypes (methodKey receiver fn.text)).drop 1)) type
  | .matchValue .., type | .matchCall .., type | .ifValue .., type | .forValue .., type | .convert .., type => .ref .value "" type

/-- Given parts, each at the type of the part in its place. -/
def lowerFields (file : File) (kind : String → RefKind) (names : List (String × String)) :
    List (Name × Value) → List String → List (String × Expr)
  | [], _ => []
  | (name, value) :: fields, type :: types =>
    (name.text, lowerValue file kind names value type) :: lowerFields file kind names fields types
  | (name, value) :: fields, [] =>
    (name.text, lowerValue file kind names value "") :: lowerFields file kind names fields []

/-- A call's values, each at its parameter's type. -/
def lowerArgs (file : File) (kind : String → RefKind) (names : List (String × String)) :
    List Value → List String → List Expr
  | [], _ => []
  | value :: values, type :: types =>
    lowerValue file kind names value type :: lowerArgs file kind names values types
  | value :: values, [] => lowerValue file kind names value "" :: lowerArgs file kind names values []
end

/-- Visit a node after everything it depends on, adding each node once. `fuel`
bounds how deep the visits go; a valid file has no loop to go round. -/
def visit (file : File) : Nat → List Node → Node → List Node
  | 0, done, _ => done
  | fuel + 1, done, n =>
    if done.contains n then done
    else
      let done := (n.deps file).foldl (visit file fuel) done
      if done.contains n then done else done ++ [n]

/-- The names of the file's values in an order where each follows what it uses,
directly or through an operation; then any not reached that way. -/
def valueNames (file : File) : List String :=
  let visited := (file.values.foldl
    (fun done v => visit file (file.nodes.length + 1) done (.value v.name.text)) []).filterMap
    fun | .value name => some name | .op .. => none | .fn _ => none
  visited ++ (file.values.map (·.name.text)).filter (!visited.contains ·)

/-- The file's values in dependency order. -/
def valueOrder (file : File) : List Buttermilk.ValueDecl :=
  (valueNames file).filterMap fun n => file.values.find? (·.name.text == n)

/-- A top-level value in the IR. -/
def lowerValueDecl (file : File) (v : Buttermilk.ValueDecl) : ValueDecl :=
  { name := v.name.text, type := v.type.text, at_ := atOf v.name.position,
    value := lowerValue file allLocal [] v.value v.type.text }

/-- A type in the IR: the file's own, with its position, or a built-in one. -/
def lowerType (builtin : Bool) (t : Buttermilk.TypeDecl) : TypeDecl :=
  let parts := fun (ps : List PartDecl) => ps.map fun p => (p.name.text, p.type.text)
  { name := t.name.text, builtin, at_ := if builtin then none else some (atOf t.name.position),
    body := match t.body with
      | .stored r => .stored r.text
      | .parts ps => .parts (parts ps)
      | .choices cs => .choices (cs.map fun c => (c.tag.text, parts c.parts))
      | .range item => .range item.text
      | .list item nonEmpty => .list item.text nonEmpty,
    limits := t.limits.map fun (lo, hi) => (lo.text.toInt!, hi.text.toInt!) }

/-- An `op` line's operations in the IR. -/
def lowerOp (file : File) (d : Buttermilk.OpDecl) : List OpDecl :=
  let type := d.type.text
  match d.form with
  | .short ops => (ops.filter (!·.op.isComparison)).map fun o =>
    { type, op := o.op, at_ := atOf o.position, body := .primitive }
  | .defined o left right body =>
    [{ type, op := o.op, at_ := atOf o.position,
       body := .defined left.text right.text
         (lowerValue file allParam [(left.text, type), (right.text, type)] body type) }]

/-- A value given to a call: a name in scope, or a part of one. -/
def lowerPrint (file : File) (kind : String → RefKind) (names : List (String × String)) :
    Value → Expr
  | .path head parts => lowerName file kind names head parts
  | _ => .number 0 ""

/-- A function's steps, with `names` its parameters and values so far, each of the
kind `kind` gives it. -/
def lowerSteps (file : File) (kind : String → RefKind) :
    List (String × String) → List Buttermilk.Step → List Step
  | _, [] => []
  | names, .bind name type value :: steps =>
    .bind name.text type.text (atOf name.position) (lowerValue file kind names value type.text) ::
      lowerSteps file kind ((name.text, type.text) :: names) steps
  | names, .call contract operation arguments :: steps =>
    .call contract.text operation.text (atOf contract.position)
      (arguments.map (lowerPrint file kind names)) :: lowerSteps file kind names steps
  | names, .ask name type contract operation arguments :: steps =>
    .ask name.text type.text (atOf name.position) contract.text operation.text
      (arguments.map (lowerPrint file kind names)) ::
      lowerSteps file kind ((name.text, type.text) :: names) steps

/-- The values in scope after `main`'s steps. -/
def finalNames : List (String × String) → List Buttermilk.Step → List (String × String)
  | names, [] => names
  | names, .bind name type _ :: steps => finalNames ((name.text, type.text) :: names) steps
  | names, .call .. :: steps => finalNames names steps
  | names, .ask name type .. :: steps => finalNames ((name.text, type.text) :: names) steps

/-- What a function returns, of this type, after its steps. -/
def lowerReturn (file : File) (kind : String → RefKind) (names : List (String × String))
    (steps : List Buttermilk.Step) (returnValue : Value) (type : String) : Expr :=
  lowerValue file kind (finalNames names steps) returnValue type

/-- A function in the IR: its parameters are what is in scope when its steps start. -/
def lowerFn (file : File) (f : FnDecl) : Function :=
  { name := f.name.text, entry := f.entry, at_ := atOf f.name.position, params := f.scope,
    result := f.result.text, needs := f.needs.map (·.text), method := f.method,
    steps := lowerSteps file (fnKind (f.params.map (·.name.text))) f.scope f.steps,
    returnValue :=
      lowerReturn file (fnKind (f.params.map (·.name.text))) f.scope f.steps f.returnValue f.result.text }

/-- The operation a test's answer is for, if the file declares it. -/
def answerOp? (file : File) (contract operation : String) : Option ContractOpDecl :=
  (file.contractNamed? contract).bind (·.opNamed? operation)

/-- The values a test's answer gives a call, each at its parameter's type: for an
`any` parameter, a name in scope, as a call gives it. -/
def lowerAnswerArgs (file : File) (names : List (String × String)) : List Value → List ParamDecl → List Expr
  | [], _ => []
  | v :: vs, p :: ps =>
    (if p.type.text == "any" then lowerPrint file allLocal names v
     else lowerValue file allLocal names v p.type.text) :: lowerAnswerArgs file names vs ps
  | v :: vs, [] => lowerValue file allLocal names v "" :: lowerAnswerArgs file names vs []

/-- A test's values and answers, up to its call, each value a local. -/
def lowerTestSteps (file : File) : List (String × String) → List TestLine → List TestStep
  | _, [] => []
  | names, .bind name type value :: lines =>
    .bind name.text type.text (atOf name.position) (lowerValue file allLocal names value type.text) ::
      lowerTestSteps file ((name.text, type.text) :: names) lines
  | names, .answer contract operation arguments value :: lines =>
    .answer contract.text operation.text (atOf contract.position)
      (lowerAnswerArgs file names arguments
        (((answerOp? file contract.text operation.text).map (·.params)).getD []))
      (lowerValue file allLocal names value
        (((answerOp? file contract.text operation.text).map (·.result.text)).getD "")) ::
      lowerTestSteps file names lines
  | _, .run .. :: _ => []

/-- A test's call to its entry point. -/
def lowerTestCall (file : File) : List (String × String) → List TestLine → Expr
  | _, [] => .number 0 ""
  | names, .bind name type _ :: lines => lowerTestCall file ((name.text, type.text) :: names) lines
  | names, .answer .. :: lines => lowerTestCall file names lines
  | names, .run fn arguments :: _ =>
    .apply fn.text (lowerArgs file allLocal names arguments (file.paramTypes fn.text))
      (((file.fnNamed? fn.text).map (·.result.text)).getD "")

/-- A test in the IR. -/
def lowerTest (file : File) (t : TestDecl) : Test :=
  { name := t.name.text, at_ := atOf t.name.position,
    steps := lowerTestSteps file [] t.lines, call := lowerTestCall file [] t.lines }

/-- A valid file's IR. -/
def lower (source : String) (file : File) : Program :=
  { source,
    types := file.types.map (fun t =>
        { lowerType false t with platform := (file.platformDir? t.name.text).map Direction.name }) ++
      builtinTypes.map (lowerType true),
    operations := file.ops.flatMap (lowerOp file),
    contracts := file.contracts.map (lowerContract file),
    values := (valueOrder file).map (lowerValueDecl file),
    functions := file.fns.map (lowerFn file),
    tests := file.tests.map (lowerTest file) }
/-- Primitive representations survive lowering. -/
theorem lower_isLong (source : String) (file : File) (type : String) :
    (lower source file).isLong type = file.isLong type := by
  simp only [Program.isLong, lower, File.isLong, File.allTypes, builtinTypes, List.append_nil, List.map_nil,
    List.any_map]
  congr 1
  apply List.any_congr <;> try rfl
  intro t
  obtain ⟨name, body⟩ := t
  cases body <;> simp [lowerType, Function.comp_def, Bool.and_assoc]
  rename_i rep
  by_cases heq : rep.text = "long" <;> simp [heq]

-- #endregion lower

-- #region runs-ir
/-- A type's defined operation in the IR: its parameters and result. -/
def Program.definedOp? (p : Program) (type : String) (op : Op) : Option (String × String × Expr) :=
  p.operations.findSome? fun d =>
    if d.type == type && d.op == op then
      match d.body with
      | .defined left right body => some (left, right, body)
      | .primitive => none
    else none

/-- A function's parameters bound to the values a call gives, in order. -/
def bindNames : List (String × String) → List Result → List (String × Result)
  | (name, _) :: ps, r :: rs => (name, r) :: bindNames ps rs
  | _, _ => []

/-- A selected arm's body is smaller than the list of arms containing it. -/
theorem selectedSteps_smaller {arms : List (String × (List Step × Expr))}
    {tag : String} {arm : String × (List Step × Expr)}
    (selected : arms.find? (·.1 == tag) = some arm) : sizeOf arm.2.1 < sizeOf arms := by
  have smaller := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some selected)
  rcases arm with ⟨_, steps, value⟩
  simp at smaller ⊢
  omega

mutual
/-- `EvalIR p env e r`: in the program `p`, with the locals or parameters in `env`,
the IR value `e` is `r`. -/
inductive EvalIR (p : Program) : List (String × Result) → Expr → Result → Prop where
  | number {env : List (String × Result)} {n : Int} {type : String} :
      EvalIR p env (.number n type) (.number n)
  | decimal {env : List (String × Result)} {bits : UInt64} {type : String} :
      EvalIR p env (.decimal bits type) (.decimal bits)
  | text {env : List (String × Result)} {s : String} {type : String} :
      EvalIR p env (.text s type) (.text s)
  | parts {env : List (String × Result)} {type : String} {fields : List (String × Expr)}
      {results : List (String × Result)} :
      EvalFieldsIR p env fields results → EvalIR p env (.parts type fields) (.parts results)
  | tag {env : List (String × Result)} {type tag : String} {fields : List (String × Expr)}
      {results : List (String × Result)} :
      EvalFieldsIR p env fields results → EvalIR p env (.tag type tag fields) (.tag tag results)
  | scoped {env : List (String × Result)} {kind : RefKind} {name type : String} {r : Result} :
      kind ≠ .value → env.lookup name = some r → EvalIR p env (.ref kind name type) r
  | value {env : List (String × Result)} {name type : String} {v : ValueDecl} {r : Result} :
      p.values.find? (·.name == name) = some v → EvalIR p [] v.value r →
      EvalIR p env (.ref .value name type) r
  | part {env : List (String × Result)} {base : Expr} {name type : String}
      {fields : List (String × Result)} {r : Result} :
      EvalIR p env base (.parts fields) → fields.lookup name = some r →
      EvalIR p env (.part base name type) r
  | choicePart {env : List (String × Result)} {base : Expr} {name type tag : String}
      {fields : List (String × Result)} {r : Result} :
      EvalIR p env base (.tag tag fields) → fields.lookup name = some r →
      EvalIR p env (.part base name type) r
  | count {env : List (String × Result)} {base : Expr} {name type : String} {rs : List Result} :
      (name == "count") = true → EvalIR p env base (.list rs) →
      EvalIR p env (.part base name type) (.number rs.length)
  | first {env : List (String × Result)} {base : Expr} {name type : String} {r : Result}
      {rs : List Result} :
      (name == "first") = true → EvalIR p env base (.list (r :: rs)) → EvalIR p env (.part base name type) r
  | list {env : List (String × Result)} {type : String} {items : List Expr} {rs : List Result} :
      EvalArgsIR p env items rs → EvalIR p env (.list type items) (.list rs)
  | primitive {env : List (String × Result)} {type : String} {op : Op} {left right : Expr}
      {a b : Int} :
      EvalIR p env left (.number a) → EvalIR p env right (.number b) → op.canEvaluate b = true →
      EvalIR p env (.call type op .primitive left right)
        (.number (op.arithmetic (p.isLong type) a b))
  | listAppend {env : List (String × Result)} {type : String} {target item : Expr}
      {items : List Result} {last : Result} :
      EvalIR p env target (.list items) → EvalIR p env item last →
      EvalIR p env (.listAppend type target item) (.list (appendItem items last))
  | range {env : List (String × Result)} {type : String} {at_ : At}
      {start upper : Expr} {a b : Int} :
      a ≤ b → EvalIR p env start (.number a) → EvalIR p env upper (.number b) →
      EvalIR p env (.range type at_ start upper) (rangeResult a b)
  | comparison {env : List (String × Result)} {operator : Op} {left right : Expr} {a b : Result} :
      EvalIR p env left a → EvalIR p env right b →
      EvalIR p env (.comparison operator left right) (.tag (conditionTag operator a b) [])
  | defined {env : List (String × Result)} {type : String} {op : Op} {left right : Expr}
      {l r : String} {body : Expr} {a b result : Result} :
      p.definedOp? type op = some (l, r, body) →
      EvalIR p env left a → EvalIR p env right b → EvalIR p [(l, a), (r, b)] body result →
      EvalIR p env (.call type op .defined left right) result
  | apply {env : List (String × Result)} {fn : String} {arguments : List Expr} {type : String}
      {g : Function} {rs : List Result} {r : Result} :
      p.functions.find? (·.name == fn) = some g → EvalArgsIR p env arguments rs →
      EvalBodyIR p (bindNames g.params rs) g.steps g.returnValue r →
      EvalIR p env (.apply fn arguments type) r
  | convert {env : List (String × Result)} {type : String} {value : Expr} {r : Result} :
      EvalIR p env value r → EvalIR p env (.convert type value) r

/-- IR parts, each evaluated. -/
inductive EvalFieldsIR (p : Program) : List (String × Result) → List (String × Expr) →
    List (String × Result) → Prop where
  | nil {env : List (String × Result)} : EvalFieldsIR p env [] []
  | cons {env : List (String × Result)} {name : String} {e : Expr} {fields : List (String × Expr)}
      {r : Result} {results : List (String × Result)} :
      EvalIR p env e r → EvalFieldsIR p env fields results →
      EvalFieldsIR p env ((name, e) :: fields) ((name, r) :: results)

/-- A call's IR values, each evaluated. -/
inductive EvalArgsIR (p : Program) : List (String × Result) → List Expr → List Result → Prop where
  | nil {env : List (String × Result)} : EvalArgsIR p env [] []
  | cons {env : List (String × Result)} {e : Expr} {es : List Expr} {r : Result} {rs : List Result} :
      EvalIR p env e r → EvalArgsIR p env es rs → EvalArgsIR p env (e :: es) (r :: rs)

/-- A function's IR body: each value it declares, then what it returns. -/
inductive EvalBodyIR (p : Program) : List (String × Result) → List Step → Expr → Result → Prop where
  | ret {env : List (String × Result)} {returnValue : Expr} {r : Result} :
      EvalIR p env returnValue r → EvalBodyIR p env [] returnValue r
  | bind {env : List (String × Result)} {name type : String} {at_ : At} {value : Expr}
      {steps : List Step} {returnValue : Expr} {a r : Result} :
      EvalIR p env value a → EvalBodyIR p ((name, a) :: env) steps returnValue r →
      EvalBodyIR p env (.bind name type at_ value :: steps) returnValue r
  | select {env : List (String × Result)} {name type tag : String} {at_ : At} {subject : Expr}
      {arms : List (String × (List Step × Expr))} {arm : String × (List Step × Expr)}
      {fields : List (String × Result)} {steps : List Step} {returnValue : Expr} {a r : Result} :
      EvalIR p env subject (.tag tag fields) → arms.find? (·.1 == tag) = some arm →
      EvalBodyIR p env arm.2.1 arm.2.2 a →
      EvalBodyIR p ((name, a) :: env) steps returnValue r →
      EvalBodyIR p env (.select name type at_ subject arms :: steps) returnValue r
  | fold {env : List (String × Result)} {name type item itemType accumulator : String} {at_ : At}
      {collection initial stepValue returnValue : Expr} {body steps : List Step}
      {values seed final result : Result} {cursor : ForCursor} :
      EvalIR p env collection values → ForCursor.ofResult values = some cursor →
      EvalIR p env initial seed → EvalFoldIR p env item accumulator body stepValue cursor seed final →
      EvalBodyIR p ((name, final) :: env) steps returnValue result →
      EvalBodyIR p env (.fold name type at_ collection item itemType accumulator initial body stepValue :: steps)
        returnValue result

/-- A pure fold feeds each iteration's value into the next iteration. -/
inductive EvalFoldIR (p : Program) : List (String × Result) → String → String →
    List Step → Expr → ForCursor → Result → Result → Prop where
  | done : cursor.advance = none → EvalFoldIR p env item accumulator body stepValue cursor state state
  | next :
      cursor.advance = some (value, rest) →
      EvalBodyIR p ((accumulator, state) :: (item, value) :: env) body stepValue nextState →
      EvalFoldIR p env item accumulator body stepValue rest nextState final →
      EvalFoldIR p env item accumulator body stepValue cursor state final

end

/-- IR values given to a call, each in turn. -/
inductive EvalAllIR (p : Program) (env : List (String × Result)) : List Expr → List Result → Prop where
  | nil : EvalAllIR p env [] []
  | cons {e : Expr} {es : List Expr} {r : Result} {rs : List Result} :
      EvalIR p env e r → EvalAllIR p env es rs → EvalAllIR p env (e :: es) (r :: rs)

mutual
/-- Running an entry point's IR steps, with its parameters and values so far in
`env`, makes the calls `lines`; then what it returns, `ret`, is `r`. -/
inductive RunsBodyIR (p : Program) (answers : List Answer) :
    Expr → List (String × Result) → List Step → List Call → Result → Prop where
  | nil {ret : Expr} {env : List (String × Result)} {r : Result} :
      EvalIR p env ret r → RunsBodyIR p answers ret env [] [] r
  | bind {ret : Expr} {env : List (String × Result)} {name type : String} {at_ : At} {value : Expr}
      {steps : List Step} {a : Result} {lines : List Call} {r : Result} :
      EvalIR p env value a → RunsBodyIR p answers ret ((name, a) :: env) steps lines r →
      RunsBodyIR p answers ret env (.bind name type at_ value :: steps) lines r
  | call {ret : Expr} {env : List (String × Result)} {contract operation : String} {at_ : At}
      {arguments : List Expr} {steps : List Step} {rs : List Result} {lines : List Call} {r : Result} :
      EvalAllIR p env arguments rs → RunsBodyIR p answers ret env steps lines r →
      RunsBodyIR p answers ret env (.call contract operation at_ arguments :: steps)
        (⟨contract, operation, rs⟩ :: lines) r
  | ask {ret : Expr} {env : List (String × Result)} {name type contract operation : String} {at_ : At}
      {arguments : List Expr} {steps : List Step} {rs : List Result} {a : Result} {lines : List Call}
      {r : Result} :
      EvalAllIR p env arguments rs →
      answers.find? (·.call == ⟨contract, operation, rs.map Result.answerKey⟩) = some ⟨⟨contract, operation, rs.map Result.answerKey⟩, a⟩ →
      RunsBodyIR p answers ret ((name, a) :: env) steps lines r →
      RunsBodyIR p answers ret env (.ask name type at_ contract operation arguments :: steps)
        (⟨contract, operation, rs⟩ :: lines) r
  | select {ret subject : Expr} {env : List (String × Result)} {name type tag : String} {at_ : At}
      {arms : List (String × (List Step × Expr))} {arm : String × (List Step × Expr)}
      {fields : List (String × Result)} {steps : List Step} {armCalls restCalls : List Call}
      {a r : Result} :
      EvalIR p env subject (.tag tag fields) → arms.find? (·.1 == tag) = some arm →
      RunsBodyIR p answers arm.2.2 env arm.2.1 armCalls a →
      RunsBodyIR p answers ret ((name, a) :: env) steps restCalls r →
      RunsBodyIR p answers ret env (.select name type at_ subject arms :: steps) (armCalls ++ restCalls) r

  | fold {env : List (String × Result)} {name type item itemType accumulator : String} {at_ : At}
      {collection initial stepValue ret : Expr} {body steps : List Step}
      {values seed final result : Result} {cursor : ForCursor} {foldCalls restCalls : List Call} :
      EvalIR p env collection values → ForCursor.ofResult values = some cursor →
      EvalIR p env initial seed → RunsFoldIR p answers env item accumulator body stepValue cursor seed foldCalls final →
      RunsBodyIR p answers ret ((name, final) :: env) steps restCalls result →
      RunsBodyIR p answers ret env (.fold name type at_ collection item itemType accumulator initial body stepValue :: steps)
        (foldCalls ++ restCalls) result

/-- An effectful fold records each iteration's calls before the next iteration. -/
inductive RunsFoldIR (p : Program) (answers : List Answer) : List (String × Result) → String → String →
    List Step → Expr → ForCursor → Result → List Call → Result → Prop where
  | done : cursor.advance = none → RunsFoldIR p answers env item accumulator body stepValue cursor state [] state
  | next :
      cursor.advance = some (value, rest) →
      RunsBodyIR p answers stepValue ((accumulator, state) :: (item, value) :: env) body firstCalls nextState →
      RunsFoldIR p answers env item accumulator body stepValue rest nextState moreCalls final →
      RunsFoldIR p answers env item accumulator body stepValue cursor state (firstCalls ++ moreCalls) final
end

/-- Running a test's IR, with its answers and values so far, records `out`. -/
inductive RunsTestIR (p : Program) :
    List Answer → List (String × Result) → List TestStep → Expr → TestRecord → Prop where
  | bind {answers : List Answer} {env : List (String × Result)} {name type : String} {at_ : At}
      {value : Expr} {steps : List TestStep} {call : Expr} {a : Result} {out : TestRecord} :
      EvalIR p env value a → RunsTestIR p answers ((name, a) :: env) steps call out →
      RunsTestIR p answers env (.bind name type at_ value :: steps) call out
  | answer {answers : List Answer} {env : List (String × Result)} {contract operation : String}
      {at_ : At} {arguments : List Expr} {value : Expr} {steps : List TestStep} {call : Expr}
      {rs : List Result} {a : Result} {out : TestRecord} :
      EvalAllIR p env arguments rs → EvalIR p env value a →
      RunsTestIR p (answers ++ [⟨⟨contract, operation, rs.map Result.answerKey⟩, a⟩]) env steps call out →
      RunsTestIR p answers env (.answer contract operation at_ arguments value :: steps) call out
  | run {answers : List Answer} {env : List (String × Result)} {fn : String} {arguments : List Expr}
      {type : String} {g : Function} {rs : List Result} {calls : List Call} {r : Result} :
      p.functions.find? (·.name == fn) = some g → EvalArgsIR p env arguments rs →
      RunsBodyIR p answers g.returnValue (bindNames g.params rs) g.steps calls r →
      RunsTestIR p answers env [] (.apply fn arguments type) ⟨fn, rs, calls, r⟩
-- #endregion runs-ir

-- #region run-ir
mutual
/-- What an IR value is, worked out with at most `fuel` steps of depth. -/
def evalExpr (p : Program) : Nat → List (String × Result) → Expr → Option Result
  | 0, _, _ => none
  | _ + 1, _, .number n _ => some (.number n)
  | _ + 1, _, .decimal bits _ => some (.decimal bits)
  | _ + 1, _, .text s _ => some (.text s)
  | fuel + 1, env, .parts _ fields => (evalFieldsIR p fuel env fields).map .parts
  | fuel + 1, env, .tag _ tg fields => (evalFieldsIR p fuel env fields).map (.tag tg)
  | _ + 1, env, .ref .local name _ => env.lookup name
  | _ + 1, env, .ref .param name _ => env.lookup name
  | fuel + 1, _, .ref .value name _ =>
    match p.values.find? (·.name == name) with
    | some v => evalExpr p fuel [] v.value
    | none => none
  | fuel + 1, env, .part base name _ =>
    match evalExpr p fuel env base with
    | some (.parts fields) => fields.lookup name
    | some (.tag _ fields) => fields.lookup name
    | some (.list rs) =>
      if name = "count" then some (.number rs.length)
      else if name = "first" then rs.head?
      else none
    | _ => none
  | fuel + 1, env, .call type op .primitive left right => do
    let a ← evalExpr p fuel env left
    let b ← evalExpr p fuel env right
    match a, b with
    | .number a, .number b =>
      if op.canEvaluate b then some (.number (op.arithmetic (p.isLong type) a b)) else none
    | _, _ => none
  | fuel + 1, env, .call type op .defined left right => do
    let a ← evalExpr p fuel env left
    let b ← evalExpr p fuel env right
    let (l, r, body) ← p.definedOp? type op
    evalExpr p fuel [(l, a), (r, b)] body
  | fuel + 1, env, .listAppend _ target item => do
    let .list items ← evalExpr p fuel env target | none
    let last ← evalExpr p fuel env item
    some (.list (appendItem items last))
  | fuel + 1, env, .range _ _ start upper => do
    let .number a ← evalExpr p fuel env start | none
    let .number b ← evalExpr p fuel env upper | none
    if a ≤ b then some (rangeResult a b) else none
  | fuel + 1, env, .comparison op left right => do
    let a ← evalExpr p fuel env left
    let b ← evalExpr p fuel env right
    some (.tag (conditionTag op a b) [])
  | fuel + 1, env, .list _ items => (evalArgsIR p fuel env items).map .list
  | fuel + 1, env, .apply fn arguments _ =>
    match p.functions.find? (·.name == fn) with
    | some g =>
      match evalArgsIR p fuel env arguments with
      | some rs => evalBodyIR p fuel (bindNames g.params rs) g.steps g.returnValue
      | none => none
    | none => none
  | fuel + 1, env, .convert _ value => evalExpr p fuel env value
termination_by fuel => (fuel, 0, 0, 0)

/-- What IR parts are. -/
def evalFieldsIR (p : Program) (fuel : Nat) (env : List (String × Result)) :
    List (String × Expr) → Option (List (String × Result))
  | [] => some []
  | (name, e) :: fields => do
    let r ← evalExpr p fuel env e
    let rs ← evalFieldsIR p fuel env fields
    some ((name, r) :: rs)
termination_by fields => (fuel, 1, fields.length, 0)

/-- What a call's IR values are. -/
def evalArgsIR (p : Program) (fuel : Nat) (env : List (String × Result)) :
    List Expr → Option (List Result)
  | [] => some []
  | e :: es => do
    let r ← evalExpr p fuel env e
    let rs ← evalArgsIR p fuel env es
    some (r :: rs)
termination_by es => (fuel, 1, es.length, 0)

/-- What a function's IR body gives. -/
def evalBodyIR (p : Program) (fuel : Nat) (env : List (String × Result)) :
    List Step → Expr → Option Result
  | [], returnValue => evalExpr p fuel env returnValue
  | .bind name _ _ value :: steps, returnValue =>
    match evalExpr p fuel env value with
    | some a => evalBodyIR p fuel ((name, a) :: env) steps returnValue
    | none => none
  | .call .. :: _, _ => none
  | .ask .. :: _, _ => none
  | .select name _ _ subject arms :: steps, returnValue =>
    match evalExpr p fuel env subject with
    | some (.tag tag _) =>
      match selected : arms.find? (·.1 == tag) with
      | some arm => do
        have smaller := selectedSteps_smaller selected
        let a ← evalBodyIR p fuel env arm.2.1 arm.2.2
        evalBodyIR p fuel ((name, a) :: env) steps returnValue
      | none => none
    | _ => none
  | .fold name _ _ collection item _ accumulator initial body stepValue :: steps, ret => do
    let values ← evalExpr p fuel env collection
    let cursor ← ForCursor.ofResult values
    let state ← evalExpr p fuel env initial
    let final ← evalFoldIR p fuel env item accumulator body stepValue cursor state
    evalBodyIR p fuel ((name, final) :: env) steps ret
termination_by steps => (fuel, 2, sizeOf steps, 0)

/-- Evaluate the body once per item, with a fresh pair of bindings. -/
def evalFoldIR (p : Program) (fuel : Nat) (env : List (String × Result)) (item accumulator : String)
    (body : List Step) (stepValue : Expr) (cursor : ForCursor) (state : Result) : Option Result :=
  match next : cursor.advance with
  | none => some state
  | some (value, rest) => do
    have smaller := ForCursor.advance_decreases next
    let state ← evalBodyIR p fuel ((accumulator, state) :: (item, value) :: env) body stepValue
    evalFoldIR p fuel env item accumulator body stepValue rest state
termination_by (fuel, 2, sizeOf body + 1, cursor.remaining)
end

/-- IR values given to a call, worked out. -/
def evalAllIR (p : Program) (env : List (String × Result)) : List Expr → Option (List Result)
  | [] => some []
  | e :: es => do
    let r ← evalExpr p evalFuel env e
    let rs ← evalAllIR p env es
    some (r :: rs)

mutual
/-- The calls running an entry point's IR steps makes, each call that asks for a
value answered from `answers`, and what it returns. -/
def runBodyIR (p : Program) (answers : List Answer) :
    Expr → List (String × Result) → List Step → Option (List Call × Result)
  | ret, env, [] => (evalExpr p evalFuel env ret).map fun r => ([], r)
  | ret, env, .bind name _ _ value :: steps =>
    match evalExpr p evalFuel env value with
    | some a => runBodyIR p answers ret ((name, a) :: env) steps
    | none => none
  | ret, env, .call contract operation _ arguments :: steps =>
    match evalAllIR p env arguments, runBodyIR p answers ret env steps with
    | some rs, some (lines, r) => some (⟨contract, operation, rs⟩ :: lines, r)
    | _, _ => none
  | ret, env, .ask name _ _ contract operation arguments :: steps =>
    match evalAllIR p env arguments with
    | some rs =>
      match answers.find? (·.call == ⟨contract, operation, rs.map Result.answerKey⟩) with
      | some ans =>
        match runBodyIR p answers ret ((name, ans.result) :: env) steps with
        | some (lines, r) => some (⟨contract, operation, rs⟩ :: lines, r)
        | none => none
      | none => none
    | none => none
  | ret, env, .select name _ _ subject arms :: steps =>
    match evalExpr p evalFuel env subject with
    | some (.tag tag _) =>
      match selected : arms.find? (·.1 == tag) with
      | some arm => do
        have smaller := selectedSteps_smaller selected
        let (armCalls, a) ← runBodyIR p answers arm.2.2 env arm.2.1
        let (restCalls, r) ← runBodyIR p answers ret ((name, a) :: env) steps
        some (armCalls ++ restCalls, r)
      | none => none
    | _ => none
  | ret, env, .fold name _ _ collection item _ accumulator initial body stepValue :: steps => do
    let values ← evalExpr p evalFuel env collection
    let cursor ← ForCursor.ofResult values
    let state ← evalExpr p evalFuel env initial
    let (foldCalls, final) ← runFoldIR p answers env item accumulator body stepValue cursor state
    let (restCalls, result) ← runBodyIR p answers ret ((name, final) :: env) steps
    some (foldCalls ++ restCalls, result)
termination_by _ _ steps => (sizeOf steps, 0)

def runFoldIR (p : Program) (answers : List Answer) (env : List (String × Result))
    (item accumulator : String) (body : List Step) (stepValue : Expr)
    (cursor : ForCursor) (state : Result) : Option (List Call × Result) :=
  match next : cursor.advance with
  | none => some ([], state)
  | some (value, rest) => do
    have smaller := ForCursor.advance_decreases next
    let (firstCalls, nextState) ← runBodyIR p answers stepValue ((accumulator, state) :: (item, value) :: env) body
    let (moreCalls, final) ← runFoldIR p answers env item accumulator body stepValue rest nextState
    some (firstCalls ++ moreCalls, final)
termination_by (sizeOf body + 1, cursor.remaining)
end

/-- What running a test's IR records. -/
def runTestIR (p : Program) :
    List Answer → List (String × Result) → List TestStep → Expr → Option TestRecord
  | answers, env, .bind name _ _ value :: steps, call =>
    match evalExpr p evalFuel env value with
    | some a => runTestIR p answers ((name, a) :: env) steps call
    | none => none
  | answers, env, .answer contract operation _ arguments value :: steps, call =>
    match evalAllIR p env arguments, evalExpr p evalFuel env value with
    | some rs, some a => runTestIR p (answers ++ [⟨⟨contract, operation, rs.map Result.answerKey⟩, a⟩]) env steps call
    | _, _ => none
  | answers, env, [], .apply fn arguments _ =>
    match p.functions.find? (·.name == fn), evalArgsIR p evalFuel env arguments with
    | some g, some rs =>
      (runBodyIR p answers g.returnValue (bindNames g.params rs) g.steps).map fun (calls, r) => ⟨fn, rs, calls, r⟩
    | _, _ => none
  | _, _, _, _ => none

/-- Each test's name and what running it records, as the reference writes it; none
for a test that does not run. -/
def runTestsIR (p : Program) : List (String × Option (List String)) :=
  p.tests.map fun t => (t.name, (runTestIR p [] [] t.steps t.call).map (TestRecord.show t.name))

mutual
/-- What `evalExpr` gives is what the IR value is. -/
theorem evalExpr_sound (p : Program) : ∀ (fuel : Nat) (env : List (String × Result)) (e : Expr)
    (r : Result), evalExpr p fuel env e = some r → EvalIR p env e r
  | 0, _, _, _, h => by simp [evalExpr] at h
  | _ + 1, _, .number .., r, h => by
    simp only [evalExpr, Option.some.injEq] at h; subst h; exact .number
  | _ + 1, _, .decimal .., r, h => by
    simp only [evalExpr, Option.some.injEq] at h; subst h; exact .decimal
  | _ + 1, _, .text .., r, h => by
    simp only [evalExpr, Option.some.injEq] at h; subst h; exact .text
  | fuel + 1, env, .convert _ value, r, h => by
    simp only [evalExpr] at h; exact .convert (evalExpr_sound p fuel env value r h)
  | fuel + 1, env, .parts _ fields, r, h => by
    simp only [evalExpr, Option.map_eq_some_iff] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    exact .parts (evalFieldsIR_sound p fuel env fields rs hrs)
  | fuel + 1, env, .tag _ _ fields, r, h => by
    simp only [evalExpr, Option.map_eq_some_iff] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    exact .tag (evalFieldsIR_sound p fuel env fields rs hrs)
  | _ + 1, _, .ref .local .., _, h => by simp only [evalExpr] at h; exact .scoped (by simp) h
  | _ + 1, _, .ref .param .., _, h => by simp only [evalExpr] at h; exact .scoped (by simp) h
  | fuel + 1, _, .ref .value name _, r, h => by
    simp only [evalExpr] at h
    split at h
    · rename_i v hv; exact .value hv (evalExpr_sound p fuel [] v.value r h)
    · cases h
  | fuel + 1, env, .part base name _, r, h => by
    simp only [evalExpr] at h
    split at h
    · rename_i fields hb; exact .part (evalExpr_sound p fuel env base _ hb) h
    · rename_i tag fields hb; exact .choicePart (evalExpr_sound p fuel env base _ hb) h
    · rename_i rs hb
      have hb' := evalExpr_sound p fuel env base _ hb
      by_cases hc : name = "count"
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; exact .count (by simp [hc]) hb'
      · by_cases hf : name = "first"
        · subst hf
          cases rs with
          | nil => simp at h
          | cons r0 rs => simp at h; subst h; exact .first (by simp) hb'
        · simp [hc, hf] at h
    · cases h
  | fuel + 1, env, .list _ items, r, h => by
    simp only [evalExpr, Option.map_eq_some_iff] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    exact .list (evalArgsIR_sound p fuel env items rs hrs)
  | fuel + 1, env, .call _ op .primitive left right, r, h => by
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    split at h
    · split at h
      · rename_i allowed
        simp only [Option.some.injEq] at h; subst h
        exact .primitive (evalExpr_sound p fuel env left _ ha) (evalExpr_sound p fuel env right _ hb) allowed
      · cases h
    · cases h
  | fuel + 1, env, .call type op .defined left right, r, h => by
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, ⟨l, rr, body⟩, hd, h⟩ := h
    exact .defined hd (evalExpr_sound p fuel env left a ha) (evalExpr_sound p fuel env right b hb)
      (evalExpr_sound p fuel _ body r h)
  | fuel + 1, env, .listAppend type target item, r, h => by
    cases targetEv : evalExpr p fuel env target with
    | none => simp [evalExpr, targetEv] at h
    | some values =>
      cases values <;> try (simp [evalExpr, targetEv] at h; done)
      simp only [evalExpr, targetEv, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨last, lastEv, rfl⟩ := h
      exact .listAppend (evalExpr_sound p fuel env target _ targetEv) (evalExpr_sound p fuel env item last lastEv)
  | fuel + 1, env, .range type at_ start upper, r, h => by
    cases ha : evalExpr p fuel env start with
    | none => simp [evalExpr, ha] at h
    | some a =>
      cases a <;> try (simp [evalExpr, ha] at h; done)
      cases hb : evalExpr p fuel env upper with
      | none => simp [evalExpr, ha, hb] at h
      | some b =>
        cases b <;> try (simp [evalExpr, ha, hb] at h; done)
        simp [evalExpr, ha, hb] at h
        obtain ⟨ordered, rfl⟩ := h
        exact .range ordered (evalExpr_sound p fuel env start _ ha) (evalExpr_sound p fuel env upper _ hb)
  | fuel + 1, env, .comparison op left right, r, h => by
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact .comparison (evalExpr_sound p fuel env left a ha) (evalExpr_sound p fuel env right b hb)
  | fuel + 1, env, .apply fn arguments _, r, h => by
    simp only [evalExpr] at h
    split at h
    · rename_i g hg
      split at h
      · rename_i rs hrs
        exact .apply hg (evalArgsIR_sound p fuel env arguments rs hrs)
          (evalBodyIR_sound p fuel _ g.steps g.returnValue r h)
      · cases h
    · cases h
termination_by fuel => (fuel, 0, 0, 0)

/-- What `evalFieldsIR` gives is what the IR parts are. -/
theorem evalFieldsIR_sound (p : Program) (fuel : Nat) (env : List (String × Result)) :
    ∀ (fields : List (String × Expr)) (rs : List (String × Result)),
    evalFieldsIR p fuel env fields = some rs → EvalFieldsIR p env fields rs
  | [], rs, h => by simp only [evalFieldsIR, Option.some.injEq] at h; subst h; exact .nil
  | (name, e) :: fields, rs, h => by
    simp only [evalFieldsIR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    exact .cons (evalExpr_sound p fuel env e r hr) (evalFieldsIR_sound p fuel env fields rs' hrs)
termination_by fields => (fuel, 1, fields.length, 0)

/-- What `evalArgsIR` gives is what a call's IR values are. -/
theorem evalArgsIR_sound (p : Program) (fuel : Nat) (env : List (String × Result)) :
    ∀ (es : List Expr) (rs : List Result), evalArgsIR p fuel env es = some rs → EvalArgsIR p env es rs
  | [], rs, h => by simp only [evalArgsIR, Option.some.injEq] at h; subst h; exact .nil
  | e :: es, rs, h => by
    simp only [evalArgsIR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    exact .cons (evalExpr_sound p fuel env e r hr) (evalArgsIR_sound p fuel env es rs' hrs)
termination_by es => (fuel, 1, es.length, 0)

/-- What `evalBodyIR` gives is what a function's IR body gives. -/
theorem evalBodyIR_sound (p : Program) (fuel : Nat) : ∀ (env : List (String × Result))
    (steps : List Step) (returnValue : Expr) (r : Result),
    evalBodyIR p fuel env steps returnValue = some r → EvalBodyIR p env steps returnValue r
  | env, [], returnValue, r, h => by
    simp only [evalBodyIR] at h
    exact .ret (evalExpr_sound p fuel env returnValue r h)
  | env, .bind name _ _ value :: steps, returnValue, r, h => by
    simp only [evalBodyIR] at h
    split at h
    · rename_i a ha
      exact .bind (evalExpr_sound p fuel env value a ha) (evalBodyIR_sound p fuel _ steps returnValue r h)
    · cases h
  | env, .call .. :: _, _, _, h => by simp [evalBodyIR] at h
  | env, .ask .. :: _, _, _, h => by simp [evalBodyIR] at h
  | env, .select name _ _ subject _ :: steps, ret, r, h => by
    simp only [evalBodyIR] at h
    split at h
    · rename_i tag fields subjectValue
      split at h
      · rename_i arm selected
        have smaller := selectedSteps_smaller selected
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨a, armResult, restResult⟩ := h
        exact .select (evalExpr_sound p fuel env subject _ subjectValue) selected
          (evalBodyIR_sound p fuel env arm.2.1 arm.2.2 a armResult)
          (evalBodyIR_sound p fuel ((name, a) :: env) steps ret r restResult)
      · cases h
    · cases h
  | env, .fold name _ _ collection item _ accumulator initial body stepValue :: steps, ret, r, h => by
    simp only [evalBodyIR, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨values, valuesEval, cursor, iterates, state, initialEval, final, folded, continued⟩ := h
    exact .fold (evalExpr_sound p fuel env collection values valuesEval) iterates
      (evalExpr_sound p fuel env initial state initialEval)
      (evalFoldIR_sound p fuel env item accumulator body stepValue cursor state final folded)
      (evalBodyIR_sound p fuel _ steps ret r continued)
termination_by _ steps => (fuel, 2, sizeOf steps, 0)

theorem evalFoldIR_sound (p : Program) (fuel : Nat) (env : List (String × Result))
    (item accumulator : String) (body : List Step) (stepValue : Expr) (cursor : ForCursor)
    (state final : Result) (h : evalFoldIR p fuel env item accumulator body stepValue cursor state = some final) :
    EvalFoldIR p env item accumulator body stepValue cursor state final := by
  rw [evalFoldIR] at h
  split at h
  · rename_i done
    cases h
    exact .done done
  · rename_i value rest advancing
    have smaller := ForCursor.advance_decreases advancing
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨middle, first, more⟩ := h
    exact .next advancing (evalBodyIR_sound p fuel _ body stepValue middle first)
      (evalFoldIR_sound p fuel env item accumulator body stepValue rest middle final more)
termination_by (fuel, 2, sizeOf body + 1, cursor.remaining)
end

/-- What `evalAllIR` gives is what the IR values are. -/
theorem evalAllIR_sound (p : Program) (env : List (String × Result)) :
    ∀ (es : List Expr) (rs : List Result), evalAllIR p env es = some rs → EvalAllIR p env es rs
  | [], rs, h => by simp [evalAllIR] at h; subst h; exact .nil
  | e :: es, rs, h => by
    simp only [evalAllIR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    exact .cons (evalExpr_sound p _ env e r hr) (evalAllIR_sound p env es rs' hrs)

/-- A call found among answers is answered by the answer found. -/
theorem find_answer {answers : List Answer} {c : Call} {ans : Answer}
    (h : answers.find? (·.call == c) = some ans) : answers.find? (·.call == c) = some ⟨c, ans.result⟩ := by
  have hc : ans.call = c := by simpa using List.find?_some h
  rw [h]; obtain ⟨call, r⟩ := ans; simp only at hc; subst hc; rfl

mutual
/-- What `runBodyIR` gives is what running the steps does. -/
theorem runBodyIR_sound (p : Program) (answers : List Answer) : ∀ (ret : Expr) (env : List (String × Result))
    (steps : List Step) (lines : List Call) (r : Result),
    runBodyIR p answers ret env steps = some (lines, r) → RunsBodyIR p answers ret env steps lines r
  | ret, env, [], lines, r, h => by
    simp only [runBodyIR, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r', hr, rfl, rfl⟩ := h
    exact .nil (evalExpr_sound p _ env ret _ hr)
  | ret, env, .bind name _ _ value :: steps, lines, r, h => by
    simp only [runBodyIR] at h
    split at h
    · rename_i a ha
      exact .bind (evalExpr_sound p _ env value a ha) (runBodyIR_sound p answers ret _ steps lines r h)
    · cases h
  | ret, env, .call _ _ _ arguments :: steps, lines, r, h => by
    simp only [runBodyIR] at h
    split at h
    · rename_i rs rest r' hr hrest
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .call (evalAllIR_sound p env arguments rs hr)
        (runBodyIR_sound p answers ret env steps rest r' hrest)
    · cases h
  | ret, env, .ask name _ _ contract operation arguments :: steps, lines, r, h => by
    simp only [runBodyIR] at h
    split at h
    · rename_i rs hrs
      split at h
      · rename_i ans hans
        split at h
        · rename_i rest r' hrest
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .ask (evalAllIR_sound p env arguments rs hrs) (find_answer hans)
            (runBodyIR_sound p answers ret _ steps rest r' hrest)
        · cases h
      · cases h
    · cases h
  | ret, env, .select name _ _ subject _ :: steps, lines, r, h => by
    simp only [runBodyIR] at h
    split at h
    · rename_i tag fields subjectValue
      split at h
      · rename_i arm selected
        have smaller := selectedSteps_smaller selected
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨⟨armCalls, a⟩, armResult, ⟨restCalls, result⟩, restResult, hresult⟩ := h
        cases hresult
        exact .select (evalExpr_sound p _ env subject _ subjectValue) selected
          (runBodyIR_sound p answers arm.2.2 env arm.2.1 armCalls a armResult)
          (runBodyIR_sound p answers ret ((name, a) :: env) steps restCalls result restResult)
      · cases h
    · cases h
  | ret, env, .fold name _ _ collection item _ accumulator initial body stepValue :: steps, lines, r, h => by
    simp only [runBodyIR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨values, valuesEval, cursor, iterates, state, initialEval, ⟨foldCalls, final⟩, folded,
      ⟨restCalls, result⟩, continued, hresult⟩ := h
    cases hresult
    exact .fold (evalExpr_sound p evalFuel env collection values valuesEval) iterates
      (evalExpr_sound p evalFuel env initial state initialEval)
      (runFoldIR_sound p answers env item accumulator body stepValue cursor state foldCalls final folded)
      (runBodyIR_sound p answers ret _ steps restCalls result continued)
termination_by _ _ steps => (sizeOf steps, 0)

theorem runFoldIR_sound (p : Program) (answers : List Answer) (env : List (String × Result))
    (item accumulator : String) (body : List Step) (stepValue : Expr) (cursor : ForCursor)
    (state : Result) (calls : List Call) (final : Result)
    (h : runFoldIR p answers env item accumulator body stepValue cursor state = some (calls, final)) :
    RunsFoldIR p answers env item accumulator body stepValue cursor state calls final := by
  rw [runFoldIR] at h
  split at h
  · rename_i done
    cases h
    exact .done done
  · rename_i value rest advancing
    have smaller := ForCursor.advance_decreases advancing
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨firstCalls, middle⟩, first, ⟨moreCalls, result⟩, more, hresult⟩ := h
    cases hresult
    exact .next advancing (runBodyIR_sound p answers stepValue _ body firstCalls middle first)
      (runFoldIR_sound p answers env item accumulator body stepValue rest middle moreCalls result more)
termination_by (sizeOf body + 1, cursor.remaining)
end

/-- What `runTestIR` gives is what running the test records. -/
theorem runTestIR_sound (p : Program) : ∀ (answers : List Answer) (env : List (String × Result))
    (steps : List TestStep) (call : Expr) (out : TestRecord),
    runTestIR p answers env steps call = some out → RunsTestIR p answers env steps call out
  | answers, env, .bind name _ _ value :: steps, call, out, h => by
    simp only [runTestIR] at h
    split at h
    · rename_i a ha
      exact .bind (evalExpr_sound p _ env value a ha) (runTestIR_sound p answers _ steps call out h)
    · cases h
  | answers, env, .answer contract operation _ arguments value :: steps, call, out, h => by
    simp only [runTestIR] at h
    split at h
    · rename_i rs a hrs ha
      exact .answer (evalAllIR_sound p env arguments rs hrs) (evalExpr_sound p _ env value a ha)
        (runTestIR_sound p _ env steps call out h)
    · cases h
  | answers, env, [], .apply fn arguments _, out, h => by
    simp only [runTestIR] at h
    split at h
    · rename_i g rs hg hrs
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨calls, r⟩, hb, rfl⟩ := h
      exact .run hg (evalArgsIR_sound p _ env arguments rs hrs) (runBodyIR_sound p _ _ _ _ calls r hb)
    · cases h
  | _, _, [], .listAppend .., _, h | _, _, [], .range .., _, h | _, _, [], .decimal .., _, h | _, _, [], .number .., _, h | _, _, [], .text .., _, h | _, _, [], .parts .., _, h
  | _, _, [], .tag .., _, h | _, _, [], .ref .., _, h | _, _, [], .part .., _, h
  | _, _, [], .call .., _, h => by simp [runTestIR] at h
-- #endregion run-ir

-- #region lower-proof
-- The file's name, which lowering only records.
variable {source : String}

/-- In a list whose keys are all different, one key means one element. -/
theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, hab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (hnd.1 b hb')
    · exact absurd hab (hnd.1 a ha')
    · exact inj_of_nodup_map hnd.2 ha' hb' hab

/-- Two lists with the same members, the second with no two of the same key, find
the same element by key. -/
theorem find?_eq_of_same_members {α : Type} (key : α → String) (A B : List α) (k : String)
    (hab : ∀ x ∈ A, x ∈ B) (hba : ∀ x ∈ B, x ∈ A) (hnd : (B.map key).Nodup) :
    A.find? (key · == k) = B.find? (key · == k) := by
  cases hb : B.find? (key · == k) with
  | none =>
    rw [List.find?_eq_none] at hb ⊢
    intro x hx
    exact hb x (hab x hx)
  | some b =>
    have hbk : key b = k := by simpa using List.find?_some hb
    have hbA := hba b (List.mem_of_find?_eq_some hb)
    cases ha : A.find? (key · == k) with
    | none =>
      have := List.find?_eq_none.mp ha b hbA
      simp [hbk] at this
    | some a =>
      have hak : key a = k := by simpa using List.find?_some ha
      have haB := hab a (List.mem_of_find?_eq_some ha)
      have := inj_of_nodup_map hnd haB (List.mem_of_find?_eq_some hb) (hak.trans hbk.symm)
      rw [this]

/-- The values in dependency order are the file's values. -/
theorem mem_valueOrder (file : File) (v : Buttermilk.ValueDecl) :
    v ∈ valueOrder file → v ∈ file.values := by
  intro h
  simp only [valueOrder, List.mem_filterMap] at h
  obtain ⟨_, _, hf⟩ := h
  exact List.mem_of_find?_eq_some hf

/-- Every value of a file whose values have different names is in dependency order. -/
theorem valueOrder_complete (file : File) (hnd : (file.values.map (·.name.text)).Nodup)
    (v : Buttermilk.ValueDecl) (hv : v ∈ file.values) : v ∈ valueOrder file := by
  simp only [valueOrder, List.mem_filterMap]
  refine ⟨v.name.text, ?_, ?_⟩
  · simp only [valueNames, List.mem_append, List.mem_filter]
    by_cases h : (List.filterMap (fun | Node.value name => some name | Node.op .. => none | Node.fn _ => none)
        (file.values.foldl (fun done v => visit file (file.nodes.length + 1) done (.value v.name.text))
          [])).contains v.name.text = true
    · exact Or.inl (List.contains_iff_mem.mp h)
    · exact Or.inr ⟨List.mem_map.mpr ⟨v, hv, rfl⟩, by simpa using h⟩
  · cases hf : file.values.find? (·.name.text == v.name.text) with
    | none => have := List.find?_eq_none.mp hf v hv; simp at this
    | some w =>
      have hw := List.mem_of_find?_eq_some hf
      have hk : w.name.text = v.name.text := by simpa using List.find?_some hf
      rw [inj_of_nodup_map hnd hw hv hk]

/-- The IR finds a top-level value by name as the file does. -/
theorem lower_values_find (file : File) (hnd : (file.values.map (·.name.text)).Nodup) (n : String) :
    (lower source file).values.find? (·.name == n) =
      (file.values.find? (·.name.text == n)).map (lowerValueDecl file) := by
  simp only [lower, List.find?_map]
  have : ((fun v : ValueDecl => v.name == n) ∘ lowerValueDecl file) =
      (fun v : Buttermilk.ValueDecl => v.name.text == n) := by
    funext v; simp [lowerValueDecl]
  rw [this, find?_eq_of_same_members (·.name.text) _ _ n (mem_valueOrder file)
    (valueOrder_complete file hnd) hnd]

/-- The IR finds a type's defined operation as the file does. -/
theorem lower_definedOp (file : File) (type : String) (op : Op) :
    (lower source file).definedOp? type op = (file.definedOp? type op).map fun x =>
      (x.1.text, x.2.1.text, lowerValue file allParam [(x.1.text, type), (x.2.1.text, type)] x.2.2 type) := by
  simp only [Program.definedOp?, lower, File.definedOp?]
  induction file.ops with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.findSome?_append, List.findSome?_cons]
    rw [ih]
    cases hf : d.form with
    | short ops =>
      have : (lowerOp file d).findSome? (fun d =>
          if (d.type == type && d.op == op) = true then
            match d.body with
            | .defined left right body => some (left, right, body)
            | .primitive => none
          else none) = none := by
        simp only [lowerOp, hf, List.findSome?_eq_none_iff, List.mem_map]
        rintro _ ⟨o, _, rfl⟩
        split <;> rfl
      rw [this]; simp
    | defined o l r body =>
      simp only [lowerOp, hf, List.findSome?_cons, List.findSome?_nil]
      by_cases hc : (d.type.text == type && o.op == op) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp [hc.1, hc.2]
      · simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hc
        by_cases ht : d.type.text = type
        · have := hc ht; simp [ht, this]
        · simp [ht]


/-- In a valid file, a type with a defined operation is not stored as a primitive. -/
theorem definedOp_not_stored (file : File) (hv : Valid file) (type : String) (op : Op)
    (x : Name × Name × Value) (h : file.definedOp? type op = some x) : isStored file type = false := by
  obtain ⟨d, hdm, hfd⟩ := List.exists_of_findSome?_eq_some h
  split at hfd
  · rename_i o _ _ _ hform
    split at hfd
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨t, ht, hff, _⟩ := hv.2.2.2.2.2.1 d hdm
      rw [hc.1] at ht
      rw [hform] at hff
      unfold isStored
      rw [ht]
      obtain ⟨tn, body⟩ := t
      cases body with
      | stored _ => cases hff
      | parts _ => rfl
      | choices _ => rfl
      | list _ _ => rfl
      | range _ => rfl
    · cases hfd
  · cases hfd

/-- Names in scope while lowering are those with results while running. -/
def ScopeOK (names : List (String × String)) (env : List (String × Result)) : Prop :=
  ∀ n, (names.lookup n).isSome = (env.lookup n).isSome

/-- Following parts in the IR gives what following them in a result gives. -/
theorem lowerParts_eval (file : File) (p : Program) (env : List (String × Result)) :
    ∀ (parts : List Name) (e : Expr) (type : String) (r0 r : Result),
    EvalIR p env e r0 → r0.project parts = some r → EvalIR p env (lowerParts file e type parts) r
  | [], _, _, r0, r, he, hp => by
    simp only [Result.project, Option.some.injEq] at hp; subst hp; exact he
  | part :: parts, e, type, r0, r, he, hp => by
    cases r0 with
    | parts fields =>
      simp only [Result.project] at hp
      split at hp
      · rename_i f hf
        exact lowerParts_eval file p env parts _ _ f r (.part he hf) hp
      · cases hp
    | number => simp [Result.project] at hp
    | decimal | text => simp [Result.project] at hp
    | tag tag fields =>
      simp only [Result.project] at hp
      split at hp
      · rename_i f hf
        exact lowerParts_eval file p env parts _ _ f r (.choicePart he hf) hp
      · cases hp
    | list rs =>
      simp only [Result.project] at hp
      by_cases hc : part.text = "count"
      · simp only [hc, beq_self_eq_true, ↓reduceIte] at hp
        have hpe : lowerParts file e type (part :: parts) =
            lowerParts file (.part e "count" ((followParts file type [part]).getD ""))
              ((followParts file type [part]).getD "") parts := by
          simp [lowerParts, hc]
        rw [hpe]
        exact lowerParts_eval file p env parts _ _ _ r (.count (by simp [hc]) he) hp
      · have hcb : (part.text == "count") = false := by simpa using hc
        simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hf : part.text = "first"
        · simp only [hf, beq_self_eq_true, ↓reduceIte] at hp
          cases rs with
          | nil => cases hp
          | cons r0 rs =>
            simp only [List.head?_cons] at hp
            have hpe : lowerParts file e type (part :: parts) =
                lowerParts file (.part e "first" ((followParts file type [part]).getD ""))
                  ((followParts file type [part]).getD "") parts := by
              simp [lowerParts, hf]
            rw [hpe]
            exact lowerParts_eval file p env parts _ _ r0 r (.first (by simp [hf]) he) hp
        · have hfb : (part.text == "first") = false := by simpa using hf
          simp [hfb] at hp

/-- A call's values give one result for each parameter's type. -/
theorem evaluatesArgs_length {file : File} :
    ∀ {env : List (String × Result)} {values : List Value} {types : List String}
      {rs : List Result}, EvaluatesArgs file env values types rs → rs.length = types.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ h => by simp [evaluatesArgs_length h]

/-- Binding a function's scope is binding its parameters. -/
theorem bindNames_scope : ∀ (ps : List ParamDecl) (rs : List Result),
    bindNames (ps.map fun p => (p.name.text, p.type.text)) rs = bindParams ps rs
  | [], _ => by simp [bindNames, bindParams]
  | _ :: _, [] => by simp [bindNames, bindParams]
  | p :: ps, r :: rs => by simp [bindNames, bindParams, bindNames_scope ps rs]

/-- A function's scope and its parameters bound to as many results have the same
names. -/
theorem scopeOK_bind : ∀ (ps : List ParamDecl) (rs : List Result), ps.length = rs.length →
    ScopeOK (ps.map fun p => (p.name.text, p.type.text)) (bindParams ps rs)
  | [], [], _ => fun n => by simp [bindParams]
  | p :: ps, r :: rs, h => by
    intro n
    simp only [List.map_cons, bindParams, List.lookup_cons]
    split <;> simp_all [scopeOK_bind ps rs (by simpa using h) n]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A name declared keeps the names in scope matching. -/
theorem scopeOK_cons {names : List (String × String)} {env : List (String × Result)}
    (hs : ScopeOK names env) (n type : String) (r : Result) :
    ScopeOK ((n, type) :: names) ((n, r) :: env) := by
  intro m
  simp only [List.lookup_cons]
  split <;> simp [hs m]

mutual
/-- Lowering keeps what a value is. -/
theorem evaluates_lower (file : File) (hv : Valid file) :
    ∀ {env : List (String × Result)} {v : Value} {type : String} {r : Result},
    Evaluates file env v type r → ∀ (kind : String → RefKind) (names : List (String × String)),
    (∀ n, kind n ≠ .value) → ScopeOK names env → EvalIR (lower source file) env (lowerValue file kind names v type) r
  | _, _, _, _, .number, kind, names, _, _ => by simp only [lowerValue]; exact .number
  | _, _, _, _, .decimal, kind, names, _, _ => by simp only [lowerValue]; exact .decimal
  | _, _, _, _, .text, kind, names, _, _ => by simp only [lowerValue]; exact .text
  | _, _, _, _, .list hi, kind, names, hk, hs => by
    simp only [lowerValue]; exact .list (evaluatesItems_lower file hv hi kind names hk hs)
  | _, _, _, _, .parts hf, kind, names, hk, hs => by
    simp only [lowerValue]; exact .parts (evaluatesFields_lower file hv hf kind names hk hs)
  | _, _, _, _, .tag hf, kind, names, hk, hs => by
    simp only [lowerValue]; exact .tag (evaluatesFields_lower file hv hf kind names hk hs)
  | _, _, _, _, .tagAlone hc, kind, names, _, _ => by
    simp only [lowerValue, List.isEmpty_nil, hc, Option.isSome_some, Bool.and_self, ↓reduceIte]
    exact .tag .nil
  | env, .path head parts, type, r, .param hcond hl hp _, kind, names, hk, hs => by
    have hnot : (parts.isEmpty && (choiceOf? file type head.text).isSome) = false := by
      cases parts with
      | nil => simp [hcond rfl]
      | cons _ _ => simp
    simp only [lowerValue, hnot, Bool.false_eq_true, ↓reduceIte, lowerName]
    have hsome := hs head.text
    rw [hl] at hsome
    cases hn : names.lookup head.text with
    | none => rw [hn] at hsome; cases hsome
    | some ty =>
      simp only
      exact lowerParts_eval file _ env parts _ ty _ r (.scoped (hk _) hl) hp
  | env, .path head parts, type, r, .value (v := w) (r := rw) hcond hl hw hev hp _, kind, names, hk, hs => by
    have hnot : (parts.isEmpty && (choiceOf? file type head.text).isSome) = false := by
      cases parts with
      | nil => simp [hcond rfl]
      | cons _ _ => simp
    simp only [lowerValue, hnot, Bool.false_eq_true, ↓reduceIte, lowerName]
    have hsome := hs head.text
    rw [hl] at hsome
    cases hn : names.lookup head.text with
    | some _ => rw [hn] at hsome; cases hsome
    | none =>
      simp only [hw, Option.map_some, Option.getD_some]
      have hfind := lower_values_find (source := source) file hv.2.2.2.2.1 head.text
      rw [hw, Option.map_some] at hfind
      have hinner := evaluates_lower file hv hev allLocal [] (fun _ => by simp [allLocal]) (fun n => by simp)
      exact lowerParts_eval file _ env parts _ _ _ r (.value hfind hinner) hp
  | _, .listAppend target item name receiver, type, _, .listAppend endpoint first last, kind, names, hk, hs => by
    simp only [lowerValue, endpoint, Option.getD_some]
    exact .listAppend (evaluates_lower file hv first kind names hk hs)
      (evaluates_lower file hv last kind names hk hs)
  | _, .range left right position, type, _, .range item ordered first last, kind, names, hk, hs => by
    simp only [lowerValue, item, Option.getD_some]
    exact .range ordered (evaluates_lower file hv first kind names hk hs)
      (evaluates_lower file hv last kind names hk hs)
  | _, .binary sym left right, type, _, .primitive (t := t) ht hb hl hr allowed, kind, names, hk, hs => by
    have hstored : isStored file type = true := by
      unfold isStored; rw [ht]; obtain ⟨tn, body⟩ := t; simp only at hb; subst hb; rfl
    simp only [lowerValue, opKind, hstored, ↓reduceIte]
    rw [← lower_isLong source file type]
    exact .primitive (evaluates_lower file hv hl kind names hk hs)
      (evaluates_lower file hv hr kind names hk hs) allowed
  | _, .binary sym left right, type, _, .defined (p := p) (q := q) (body := body) hdef hl hr hbody,
      kind, names, hk, hs => by
    have hstored := definedOp_not_stored file hv type sym.op _ hdef
    simp only [lowerValue, opKind, hstored, hdef, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
    have hd := lower_definedOp (source := source) file type sym.op
    rw [hdef, Option.map_some] at hd
    refine .defined hd (evaluates_lower file hv hl kind names hk hs)
      (evaluates_lower file hv hr kind names hk hs) ?_
    refine evaluates_lower file hv hbody allParam _ (fun _ => by simp [allParam]) (fun n => ?_)
    simp only [List.lookup_cons, List.lookup_nil]
    split <;> (try split) <;> rfl
  | _, .call fn arguments, type, r, .call (f := f) (rs := rs) hf hargs hbody, kind, names, hk, hs => by
    have htypes : file.paramTypes fn.text = f.params.map (·.type.text) := by
      simp [File.paramTypes, hf]
    simp only [lowerValue, htypes]
    have hfind : (lower source file).functions.find? (·.name == fn.text) = some (lowerFn file f) := by
      simp only [lower, List.find?_map]
      have hc : ((fun g : Function => g.name == fn.text) ∘ lowerFn file) =
          (fun g : FnDecl => g.name.text == fn.text) := by
        funext g; simp [lowerFn]
      rw [hc]
      unfold File.fnNamed? at hf
      rw [hf]
      rfl
    refine .apply hfind (evaluatesArgs_lower file hv hargs kind names hk hs) ?_
    have hlen := evaluatesArgs_length hargs
    simp only [lowerFn, FnDecl.scope]
    rw [bindNames_scope]
    exact evaluatesBody_lower file hv hbody _ _ (fun n => by unfold fnKind; split <;> simp)
      (scopeOK_bind f.params rs (by simpa using hlen.symm))

  | _, .method target fn arguments receiver, type, r,
      .method (f := f) (a := a) (rs := rs) hf hne ht hargs hbody, kind, names, hk, hs => by
    have htypes : file.paramTypes (methodKey receiver fn.text) = f.params.map (·.type.text) := by
      simp [File.paramTypes, hf]
    simp only [lowerValue, htypes]
    have hfind : (lower source file).functions.find? (·.name == methodKey receiver fn.text) =
        some (lowerFn file f) := by
      simp only [lower, List.find?_map]
      have hc : ((fun g : Function => g.name == methodKey receiver fn.text) ∘ lowerFn file) =
          (fun g : FnDecl => g.name.text == methodKey receiver fn.text) := by
        funext g; simp [lowerFn]
      rw [hc]
      unfold File.fnNamed? at hf
      rw [hf]
      rfl
    have hargs' := evaluatesArgs_lower file hv hargs kind names hk hs
    rw [List.map_drop] at hargs'
    refine .apply hfind (.cons (evaluates_lower file hv ht kind names hk hs) hargs') ?_
    have hlen := evaluatesArgs_length hargs
    simp only [List.length_map, List.length_drop] at hlen
    have hpos : 0 < f.params.length := List.length_pos_iff.mpr hne
    simp only [lowerFn, FnDecl.scope]
    rw [bindNames_scope]
    exact evaluatesBody_lower file hv hbody _ _ (fun n => by unfold fnKind; split <;> simp)
      (scopeOK_bind f.params (a :: rs) (by simp; omega))

/-- Lowering keeps what given parts are. -/
theorem evaluatesFields_lower (file : File) (hv : Valid file) :
    ∀ {env : List (String × Result)} {fields : List (Name × Value)} {types : List String}
      {results : List (String × Result)},
    EvaluatesFields file env fields types results → ∀ (kind : String → RefKind) (names : List (String × String)),
    (∀ n, kind n ≠ .value) → ScopeOK names env →
      EvalFieldsIR (lower source file) env (lowerFields file kind names fields types) results
  | _, _, _, _, .nil, _, _, _, _ => by simp only [lowerFields]; exact .nil
  | _, _, _, _, .cons he hrest, kind, names, hk, hs => by
    simp only [lowerFields]
    exact .cons (evaluates_lower file hv he kind names hk hs)
      (evaluatesFields_lower file hv hrest kind names hk hs)

/-- Lowering keeps what a list's items are. -/
theorem evaluatesItems_lower (file : File) (hv : Valid file) :
    ∀ {env : List (String × Result)} {vs : List Value} {type : String} {rs : List Result},
    EvaluatesItems file env vs type rs → ∀ (kind : String → RefKind) (names : List (String × String)),
    (∀ n, kind n ≠ .value) → ScopeOK names env →
      EvalArgsIR (lower source file) env (lowerArgs file kind names vs (vs.map fun _ => type)) rs
  | _, _, _, _, .nil, _, _, _, _ => by simp only [List.map_nil, lowerArgs]; exact .nil
  | _, _, _, _, .cons he hrest, kind, names, hk, hs => by
    simp only [List.map_cons, lowerArgs]
    exact .cons (evaluates_lower file hv he kind names hk hs)
      (evaluatesItems_lower file hv hrest kind names hk hs)

/-- Lowering keeps what a call's values are. -/
theorem evaluatesArgs_lower (file : File) (hv : Valid file) :
    ∀ {env : List (String × Result)} {values : List Value} {types : List String}
      {rs : List Result},
    EvaluatesArgs file env values types rs → ∀ (kind : String → RefKind) (names : List (String × String)),
    (∀ n, kind n ≠ .value) → ScopeOK names env →
      EvalArgsIR (lower source file) env (lowerArgs file kind names values types) rs
  | _, _, _, _, .nil, _, _, _, _ => by simp only [lowerArgs]; exact .nil
  | _, _, _, _, .cons he hrest, kind, names, hk, hs => by
    simp only [lowerArgs]
    exact .cons (evaluates_lower file hv he kind names hk hs)
      (evaluatesArgs_lower file hv hrest kind names hk hs)

/-- Lowering keeps what a function's body gives. -/
theorem evaluatesBody_lower (file : File) (hv : Valid file) :
    ∀ {env : List (String × Result)} {steps : List Buttermilk.Step} {returnValue : Value}
      {type : String} {r : Result},
    EvaluatesBody file env steps returnValue type r → ∀ (kind : String → RefKind)
      (names : List (String × String)), (∀ n, kind n ≠ .value) → ScopeOK names env →
      EvalBodyIR (lower source file) env (lowerSteps file kind names steps)
        (lowerReturn file kind names steps returnValue type) r
  | _, _, _, _, _, .ret he, kind, names, hk, hs => by
    simp only [lowerSteps, lowerReturn, finalNames]
    exact .ret (evaluates_lower file hv he kind names hk hs)
  | _, .bind n t v :: rest, rv, ty, _, .bind (a := a) he hrest, kind, names, hk, hs => by
    simp only [lowerSteps]
    have hret : lowerReturn file kind names (.bind n t v :: rest) rv ty =
        lowerReturn file kind ((n.text, t.text) :: names) rest rv ty := by
      simp [lowerReturn, finalNames]
    rw [hret]
    exact .bind (evaluates_lower file hv he kind names hk hs)
      (evaluatesBody_lower file hv hrest kind _ hk (scopeOK_cons hs n.text t.text a))
end

/-- Lowering keeps what a value given to a call is. -/
theorem prints_lower (file : File) (hv : Valid file) {env : List (String × Result)} {v : Value}
    {r : Result} (h : Prints file env v r) (kind : String → RefKind) (hk : ∀ n, kind n ≠ .value)
    (names : List (String × String)) (hs : ScopeOK names env) :
    EvalIR (lower source file) env (lowerPrint file kind names v) r := by
  cases h with
  | @«local» head _ _ _ hl hp =>
    simp only [lowerPrint, lowerName]
    have hsome := hs head.text
    rw [hl] at hsome
    cases hn : names.lookup _ with
    | none => rw [hn] at hsome; cases hsome
    | some ty => exact lowerParts_eval file _ env _ _ ty _ r (.scoped (hk _) hl) hp
  | @value head _ _ _ _ hl hw hev hp =>
    simp only [lowerPrint, lowerName]
    have hsome := hs head.text
    rw [hl] at hsome
    cases hn : names.lookup _ with
    | some _ => rw [hn] at hsome; cases hsome
    | none =>
      simp only [hw, Option.map_some, Option.getD_some]
      have hfind := lower_values_find (source := source) file hv.2.2.2.2.1 head.text
      rw [hw, Option.map_some] at hfind
      exact lowerParts_eval file _ env _ _ _ _ r
        (.value hfind (evaluates_lower file hv hev allLocal [] (fun _ => by simp [allLocal]) (fun n => by simp))) hp

/-- Lowering keeps what the values given to a call are. -/
theorem printsAll_lower (file : File) (hv : Valid file) {env : List (String × Result)} :
    ∀ {vs : List Value} {rs : List Result}, PrintsAll file env vs rs →
      ∀ (kind : String → RefKind), (∀ n, kind n ≠ .value) → ∀ (names : List (String × String)),
      ScopeOK names env → EvalAllIR (lower source file) env (vs.map (lowerPrint file kind names)) rs
  | _, _, .nil, _, _, _, _ => .nil
  | _, _, .cons h hs, kind, hk, names, hsc =>
    .cons (prints_lower file hv h kind hk names hsc) (printsAll_lower file hv hs kind hk names hsc)

/-- Lowering keeps what running an entry point's steps does. -/
theorem runsBody_lower (file : File) (hv : Valid file) (answers : List Answer) (returnValue : Value)
    (type : String) (kind : String → RefKind) (hk : ∀ n, kind n ≠ .value) :
    ∀ {env : List (String × Result)} {steps : List Buttermilk.Step} {lines : List Call} {r : Result},
    RunsBody file answers returnValue type env steps lines r → ∀ (names : List (String × String)),
    ScopeOK names env →
      RunsBodyIR (lower source file) answers (lowerReturn file kind names steps returnValue type) env
        (lowerSteps file kind names steps) lines r
  | _, _, _, _, .nil he, names, hs => .nil (evaluates_lower file hv he kind names hk hs)
  | _, _, _, _, .bind he hrest, names, hs => by
    simp only [lowerSteps]
    refine .bind (evaluates_lower file hv he kind names hk hs) ?_
    have hret : ∀ n t v rest, lowerReturn file kind names (.bind n t v :: rest) returnValue type =
        lowerReturn file kind ((n.text, t.text) :: names) rest returnValue type := by
      intros; simp [lowerReturn, finalNames]
    rw [hret]
    exact runsBody_lower file hv answers returnValue type kind hk hrest _ (scopeOK_cons hs _ _ _)
  | _, _, _, _, .call hp hrest, names, hs => by
    simp only [lowerSteps]
    have hret : ∀ c o args rest, lowerReturn file kind names (.call c o args :: rest) returnValue type =
        lowerReturn file kind names rest returnValue type := by
      intros; simp [lowerReturn, finalNames]
    rw [hret]
    exact .call (printsAll_lower file hv hp kind hk names hs)
      (runsBody_lower file hv answers returnValue type kind hk hrest names hs)
  | _, _, _, _, .ask hp hans hrest, names, hs => by
    simp only [lowerSteps]
    have hret : ∀ n t c o args rest, lowerReturn file kind names (.ask n t c o args :: rest) returnValue type =
        lowerReturn file kind ((n.text, t.text) :: names) rest returnValue type := by
      intros; simp [lowerReturn, finalNames]
    rw [hret]
    exact .ask (printsAll_lower file hv hp kind hk names hs) hans
      (runsBody_lower file hv answers returnValue type kind hk hrest _ (scopeOK_cons hs _ _ _))

/-- Lowering keeps what the values a test's answer gives are. -/
theorem answerArgs_lower (file : File) (hv : Valid file) {env : List (String × Result)} :
    ∀ {vs : List Value} {ps : List ParamDecl} {rs : List Result}, AnswerArgs file env vs ps rs →
      ∀ (names : List (String × String)), ScopeOK names env →
      EvalAllIR (lower source file) env (lowerAnswerArgs file names vs ps) rs
  | _, _, _, .nil, _, _ => by simp only [lowerAnswerArgs]; exact .nil
  | _, _, _, .any ht hp hrest, names, hs => by
    simp only [lowerAnswerArgs, ht, beq_self_eq_true, ↓reduceIte]
    exact .cons (prints_lower file hv hp allLocal (fun _ => by simp [allLocal]) names hs)
      (answerArgs_lower file hv hrest names hs)
  | _, _, _, .typed (p := q) ht he hrest, names, hs => by
    have hb : (q.type.text == "any") = false := by simpa using ht
    simp only [lowerAnswerArgs, hb, Bool.false_eq_true, ↓reduceIte]
    exact .cons (evaluates_lower file hv he allLocal names (fun _ => by simp [allLocal]) hs)
      (answerArgs_lower file hv hrest names hs)

/-- In the IR, a function is found by its name as in the file. -/
theorem lower_fn_find (file : File) {name : String} {f : FnDecl} (hf : file.fnNamed? name = some f) :
    (lower source file).functions.find? (·.name == name) = some (lowerFn file f) := by
  simp only [lower, List.find?_map]
  have hc : ((fun g : Function => g.name == name) ∘ lowerFn file) =
      (fun g : FnDecl => g.name.text == name) := by
    funext g; simp [lowerFn]
  rw [hc]
  unfold File.fnNamed? at hf
  rw [hf]
  rfl

/-- Lowering keeps what running a test's lines records. -/
theorem runsTestLines_lower (file : File) (hv : Valid file) :
    ∀ {answers : List Answer} {env : List (String × Result)} {lines : List TestLine} {out : TestRecord},
    RunsTestLines file answers env lines out → ∀ (names : List (String × String)), ScopeOK names env →
      RunsTestIR (lower source file) answers env (lowerTestSteps file names lines)
        (lowerTestCall file names lines) out
  | _, _, _, _, .bind he hrest, names, hs => by
    simp only [lowerTestSteps, lowerTestCall]
    exact .bind (evaluates_lower file hv he allLocal names (fun _ => by simp [allLocal]) hs)
      (runsTestLines_lower file hv hrest _ (scopeOK_cons hs _ _ _))
  | _, _, .answer contract operation _ _ :: _, _, .answer (o := o) hc ho hargs hv' hrest, names, hs => by
    have hop : answerOp? file contract.text operation.text = some o := by simp [answerOp?, hc, ho]
    simp only [lowerTestSteps, lowerTestCall, hop, Option.map_some, Option.getD_some]
    exact .answer (answerArgs_lower file hv hargs names hs)
      (evaluates_lower file hv hv' allLocal names (fun _ => by simp [allLocal]) hs)
      (runsTestLines_lower file hv hrest names hs)
  | _, _, .run fn arguments :: _, _, .run (f := f) (rs := rs) hf hargs hbody, names, hs => by
    have htypes : file.paramTypes fn.text = f.params.map (·.type.text) := by
      simp [File.paramTypes, hf]
    simp only [lowerTestSteps, lowerTestCall, htypes]
    refine .run (lower_fn_find file hf)
      (evaluatesArgs_lower file hv hargs allLocal names (fun _ => by simp [allLocal]) hs) ?_
    have hlen := evaluatesArgs_length hargs
    simp only [lowerFn, FnDecl.scope]
    rw [bindNames_scope]
    exact runsBody_lower file hv _ _ _ _ (fun n => by unfold fnKind; split <;> simp) hbody _
      (scopeOK_bind f.params rs (by simpa using hlen.symm))

mutual
/-- An IR value is one thing. -/
theorem evalIR_det {p : Program} :
    ∀ {env : List (String × Result)} {e : Expr} {r r' : Result},
    EvalIR p env e r → EvalIR p env e r' → r = r'
  | _, _, _, _, .number, .number => rfl
  | _, _, _, _, .decimal, .decimal => rfl
  | _, _, _, _, .text, .text => rfl
  | _, _, _, _, .convert h, .convert h' => evalIR_det h h'
  | _, _, _, _, .parts h, .parts h' => by rw [evalFieldsIR_det h h']
  | _, _, _, _, .tag h, .tag h' => by rw [evalFieldsIR_det h h']
  | _, _, _, _, .scoped _ h, .scoped _ h' => by rw [h] at h'; cases h'; rfl
  | _, _, _, _, .scoped hk _, .value _ _ => absurd rfl hk
  | _, _, _, _, .value _ _, .scoped hk _ => absurd rfl hk
  | _, _, _, _, .value hv he, .value hv' he' => by
    rw [hv] at hv'; cases hv'; exact evalIR_det he he'
  | _, _, _, _, .part hb hl, .part hb' hl' => by
    have := evalIR_det hb hb'; cases this; rw [hl] at hl'; cases hl'; rfl
  | _, _, _, _, .choicePart hb hl, .choicePart hb' hl' => by
    have := evalIR_det hb hb'; cases this; rw [hl] at hl'; cases hl'; rfl
  | _, _, _, _, .part hb _, .choicePart hb' _ => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .choicePart hb _, .part hb' _ => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .choicePart hb _, .count _ hb' => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .count _ hb, .choicePart hb' _ => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .choicePart hb _, .first _ hb' => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .first _ hb, .choicePart hb' _ => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .part hb _, .count _ hb' => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .count _ hb, .part hb' _ => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .part hb _, .first _ hb' => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .first _ hb, .part hb' _ => by have := evalIR_det hb hb'; cases this
  | _, _, _, _, .count _ hb, .count _ hb' => by have := evalIR_det hb hb'; cases this; rfl
  | _, _, _, _, .first _ hb, .first _ hb' => by have := evalIR_det hb hb'; cases this; rfl
  | _, _, _, _, .count h1 _, .first h2 _ => by simp only [beq_iff_eq] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  | _, _, _, _, .first h1 _, .count h2 _ => by simp only [beq_iff_eq] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  | _, _, _, _, .list h, .list h' => by rw [evalArgsIR_det h h']
  | _, _, _, _, .primitive ha hb _, .primitive ha' hb' _ => by
    have h1 := evalIR_det ha ha'; have h2 := evalIR_det hb hb'
    cases h1; cases h2; rfl
  | _, _, _, _, .listAppend ha hb, .listAppend ha' hb' => by
    cases evalIR_det ha ha'
    cases evalIR_det hb hb'
    rfl
  | _, _, _, _, .range _ ha hb, .range _ ha' hb' => by
    have h1 := evalIR_det ha ha'; have h2 := evalIR_det hb hb'
    cases h1; cases h2; rfl
  | _, _, _, _, .comparison ha hb, .comparison ha' hb' => by
    have h1 := evalIR_det ha ha'; have h2 := evalIR_det hb hb'
    cases h1; cases h2; rfl
  | _, _, _, _, .defined hd ha hb hbody, .defined hd' ha' hb' hbody' => by
    rw [hd] at hd'; cases hd'
    have h1 := evalIR_det ha ha'; have h2 := evalIR_det hb hb'
    cases h1; cases h2; exact evalIR_det hbody hbody'
  | _, _, _, _, .apply hf ha hb, .apply hf' ha' hb' => by
    rw [hf] at hf'; cases hf'
    have := evalArgsIR_det ha ha'; subst this
    exact evalBodyIR_det hb hb'
termination_by structural _ _ _ _ h _ => h

/-- IR parts are one thing each. -/
theorem evalFieldsIR_det {p : Program} :
    ∀ {env : List (String × Result)} {fields : List (String × Expr)} {rs rs' : List (String × Result)},
    EvalFieldsIR p env fields rs → EvalFieldsIR p env fields rs' → rs = rs'
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, .cons h hs, .cons h' hs' => by rw [evalIR_det h h', evalFieldsIR_det hs hs']
termination_by structural _ _ _ _ h _ => h

/-- A call's IR values are one thing each. -/
theorem evalArgsIR_det {p : Program} :
    ∀ {env : List (String × Result)} {es : List Expr} {rs rs' : List Result},
    EvalArgsIR p env es rs → EvalArgsIR p env es rs' → rs = rs'
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, .cons h hs, .cons h' hs' => by rw [evalIR_det h h', evalArgsIR_det hs hs']
termination_by structural _ _ _ _ h _ => h

/-- A function's IR body gives one thing. -/
theorem evalBodyIR_det {p : Program} :
    ∀ {env : List (String × Result)} {steps : List Step} {rv : Expr} {r r' : Result},
    EvalBodyIR p env steps rv r → EvalBodyIR p env steps rv r' → r = r'
  | _, _, _, _, _, .ret h, .ret h' => evalIR_det h h'
  | _, _, _, _, _, .bind h hs, .bind h' hs' => by
    have := evalIR_det h h'; subst this; exact evalBodyIR_det hs hs'
  | _, _, _, _, _, .select hs ha hb hr, .select hs' ha' hb' hr' => by
    have same := evalIR_det hs hs'
    cases same
    rw [ha] at ha'
    cases ha'
    have sameBody := evalBodyIR_det hb hb'
    cases sameBody
    exact evalBodyIR_det hr hr'
  | _, _, _, _, _, .fold values cursor initial folded continued, .fold values' cursor' initial' folded' continued' => by
    cases evalIR_det values values'
    rw [cursor] at cursor'
    cases cursor'
    cases evalIR_det initial initial'
    cases evalFoldIR_det folded folded'
    exact evalBodyIR_det continued continued'
termination_by structural _ _ _ _ _ h _ => h

theorem evalFoldIR_det {p : Program} {env : List (String × Result)} {item accumulator : String}
    {body : List Step} {stepValue : Expr} :
    ∀ {cursor state a b}, EvalFoldIR p env item accumulator body stepValue cursor state a →
      EvalFoldIR p env item accumulator body stepValue cursor state b → a = b
  | _, _, _, _, .done _, .done _ => rfl
  | _, _, _, _, .done done, .next advance _ _ => by rw [done] at advance; contradiction
  | _, _, _, _, .next advance _ _, .done done => by rw [done] at advance; contradiction
  | _, _, _, _, .next advance first tail, .next advance' first' tail' => by
    rw [advance] at advance'
    cases advance'
    cases evalBodyIR_det first first'
    exact evalFoldIR_det tail tail'
termination_by structural _ _ _ _ h _ => h

end

/-- A select evaluates the arm found for the subject's tag, then continues
with that arm's value bound to the select result. -/
theorem evalSelectIR_iff {p : Program} {env : List (String × Result)}
    {name type tag : String} {at_ : At} {subject returnValue : Expr}
    {fields : List (String × Result)} {arms : List (String × (List Step × Expr))}
    {arm : String × (List Step × Expr)} {steps : List Step} {result : Result}
    (subjectValue : EvalIR p env subject (.tag tag fields))
    (found : arms.find? (·.1 == tag) = some arm) :
    EvalBodyIR p env (.select name type at_ subject arms :: steps) returnValue result ↔
      ∃ value, EvalBodyIR p env arm.2.1 arm.2.2 value ∧
        EvalBodyIR p ((name, value) :: env) steps returnValue result := by
  constructor
  · intro outcome
    cases outcome with
    | select evaluated found' chosen continued =>
      have same := evalIR_det subjectValue evaluated
      injection same with sameTag
      rw [← sameTag, found] at found'
      cases found'
      exact ⟨_, chosen, continued⟩
  · rintro ⟨_, chosen, continued⟩
    exact .select subjectValue found chosen continued

/-- IR values given to a call are one thing each. -/
theorem evalAllIR_det {p : Program} {env : List (String × Result)} :
    ∀ {es : List Expr} {rs rs' : List Result}, EvalAllIR p env es rs → EvalAllIR p env es rs' → rs = rs'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by rw [evalIR_det h h', evalAllIR_det hs hs']

mutual
/-- Running an entry point's IR steps makes one list of calls, and returns one thing. -/
theorem runsBodyIR_det {p : Program} {answers : List Answer} :
    ∀ {ret : Expr} {env : List (String × Result)} {steps : List Step} {lines lines' : List Call} {r r' : Result},
    RunsBodyIR p answers ret env steps lines r → RunsBodyIR p answers ret env steps lines' r' →
      lines = lines' ∧ r = r'
  | _, _, _, _, _, _, _, .nil h, .nil h' => by
    have := evalIR_det h h'; cases this; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .bind h hs, .bind h' hs' => by
    have := evalIR_det h h'; subst this; exact runsBodyIR_det hs hs'
  | _, _, _, _, _, _, _, .call h hs, .call h' hs' => by
    rw [evalAllIR_det h h']
    obtain ⟨rfl, rfl⟩ := runsBodyIR_det hs hs'
    exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .ask h ha hs, .ask h' ha' hs' => by
    have := evalAllIR_det h h'; subst this
    rw [ha] at ha'; cases ha'
    obtain ⟨rfl, rfl⟩ := runsBodyIR_det hs hs'
    exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .select hs ha hb hr, .select hs' ha' hb' hr' => by
    have same := evalIR_det hs hs'
    cases same
    rw [ha] at ha'
    cases ha'
    obtain ⟨rfl, rfl⟩ := runsBodyIR_det hb hb'
    obtain ⟨rfl, rfl⟩ := runsBodyIR_det hr hr'
    exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .fold values cursor initial folded rest, .fold values' cursor' initial' folded' rest' => by
    cases evalIR_det values values'
    rw [cursor] at cursor'
    cases cursor'
    cases evalIR_det initial initial'
    obtain ⟨rfl, rfl⟩ := runsFoldIR_det folded folded'
    obtain ⟨rfl, rfl⟩ := runsBodyIR_det rest rest'
    exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ _ _ _ h _ => h

theorem runsFoldIR_det {p : Program} {answers : List Answer}
    {env : List (String × Result)} {item accumulator : String} {body : List Step} {stepValue : Expr} :
    ∀ {cursor state calls calls' result result'},
      RunsFoldIR p answers env item accumulator body stepValue cursor state calls result →
      RunsFoldIR p answers env item accumulator body stepValue cursor state calls' result' →
      calls = calls' ∧ result = result'
  | _, _, _, _, _, _, .done _, .done _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, .done done, .next advance _ _ => by rw [done] at advance; contradiction
  | _, _, _, _, _, _, .next advance _ _, .done done => by rw [done] at advance; contradiction
  | _, _, _, _, _, _, .next advance first rest, .next advance' first' rest' => by
    rw [advance] at advance'
    cases advance'
    obtain ⟨rfl, rfl⟩ := runsBodyIR_det first first'
    obtain ⟨rfl, rfl⟩ := runsFoldIR_det rest rest'
    exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ _ _ h _ => h
end

/-- Running a test's IR records one thing. -/
theorem runsTestIR_det {p : Program} :
    ∀ {answers : List Answer} {env : List (String × Result)} {steps : List TestStep} {call : Expr}
      {out out' : TestRecord},
    RunsTestIR p answers env steps call out → RunsTestIR p answers env steps call out' → out = out'
  | _, _, _, _, _, _, .bind h hs, .bind h' hs' => by
    have := evalIR_det h h'; subst this; exact runsTestIR_det hs hs'
  | _, _, _, _, _, _, .answer h ha hs, .answer h' ha' hs' => by
    have := evalAllIR_det h h'; subst this
    have := evalIR_det ha ha'; subst this
    exact runsTestIR_det hs hs'
  | _, _, _, _, _, _, .run hg ha hb, .run hg' ha' hb' => by
    rw [hg] at hg'; cases hg'
    have := evalArgsIR_det ha ha'; subst this
    obtain ⟨rfl, rfl⟩ := runsBodyIR_det hb hb'
    rfl

-- #region lower-preserves
/-- Lowering keeps what a test records: when a valid file's test records `out`, its
IR's test records `out`, and nothing else. -/
theorem lower_preserves_test (source : String) (file : File) (hv : Valid file) (t : TestDecl)
    (out : TestRecord) (h : RunsTest file t out) (out' : TestRecord) :
    RunsTestIR (lower source file) [] [] (lowerTest file t).steps (lowerTest file t).call out' ↔ out' = out := by
  have hir := runsTestLines_lower (source := source) file hv h [] (fun _ => by simp)
  constructor
  · intro h'; exact runsTestIR_det h' hir
  · rintro rfl; exact hir
-- #endregion lower-preserves
-- #endregion lower-proof

end Buttermilk.IR
