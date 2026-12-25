import Buttermilk.File
import Buttermilk.Valid
import Buttermilk.Primitive

/-!
# Names and what they refer to

Every name in a file, each with the declaration it refers to (notebook:
reference/editors). A use refers to a declaration by the rules the checker
applies (`fitErrors`, `nameType`, `choiceOf?` and `stepsErrors` in Check.lean):

- a type, to the first `type` declared with that name;
- a name alone where a value of a type with choices is expected, to that type's
  choice with that tag, when it has one (`fitErrors` reads it as a tag first);
- a value's head, to a parameter of the `op` it is in or a value `main` declared
  before it, or else to a value declared with `let`;
- a tag with parts, to the choice of the expected type;
- a part in a value, to the part of that name the value's type declares;
- an operation, to the first `op` line that declares it for the expected type;
- a contract, in a need or a call, to the first `contract` declared with that name,
  and a call's operation to that contract's operation of that name.

A declaration refers to itself. A primitive and a built-in type refer to the
language's own declaration of them, which has no line in the file (line 0). A number or text
refers to nothing, but is listed with its type; a name the checker does not
resolve is not listed.

Each listed name carries the type of the value it is, when it is one: the type
the checker gives it, or for a number the type expected where it is written.
-/

namespace Buttermilk

/-- A name as written, the declaration it refers to, and the type of the value it
is: none for a number's declaration, and `""` for what is not a value, such as a
type or a contract. -/
structure Occurrence where
  name : Name
  decl : Option Name
  type : String := ""
  deriving Repr

/-- The names in scope for a value, newest first: each with its type and where it
is declared. -/
abbrev Scope := List (String × String × Name)

/-- The language's own declaration of a built-in, on no line of the file. -/
def builtinDecl (text : String) : Name := ⟨text, ⟨0, 0⟩⟩

/-- Whether a declaration is the language's own, on no line of the file. -/
def Name.isBuiltin (name : Name) : Bool := name.position.line == 0

/-- What the language says a built-in is: a primitive or a built-in type. -/
def builtinDescription? (text : String) : Option String :=
  match Primitive.ofName? text with
  | some .int => some "`int`: a primitive, a signed 32-bit integer"
  | some .double => some "`double`: a primitive, IEEE 754 binary64"
  | some .long => some "`long`: a primitive, a signed 64-bit integer"
  | some .string => some "`string`: a primitive, text"
  | none =>
    none

/-- A use of a type: the first one the file declares with its name, or a built-in
type or primitive. -/
def typeUse (file : File) (name : Name) : List Occurrence :=
  match file.types.find? (·.name.text == name.text) with
  | some t => [⟨name, some t.name, ""⟩]
  | none =>
    if (builtinDescription? name.text).isSome then
      [⟨name, some (builtinDecl name.text), ""⟩]
    else []

/-- A use of a contract, `Console`: the first one the file declares with its name. -/
def contractUse (file : File) (name : Name) : List Occurrence :=
  match file.contractNamed? name.text with
  | some c => [⟨name, some c.name, ""⟩]
  | none => []

/-- A use of a contract's operation, `print` in `Console.print`. -/
def operationUse (file : File) (contract operation : Name) : List Occurrence :=
  match (file.contractNamed? contract.text).bind (·.opNamed? operation.text) with
  | some o => [⟨operation, some o.name, ""⟩]
  | none => []

/-- The operation as written, as a name: `+` at its place. -/
def OpSym.name (sym : OpSym) : Name := ⟨sym.op.symbol, sym.position⟩

/-- A use of an operation on a type: the first `op` line that declares it for that
type (`declares`). -/
def opUse (file : File) (type : String) (sym : OpSym) : List Occurrence :=
  match (file.ops.filter (·.type.text == type)).flatMap OpDecl.symbols |>.find? (·.op == sym.op) with
  | some decl => [⟨sym.name, some decl.name, ""⟩]
  | none => []

/-- The value or parameter a name is, and its type: the scope first, then the
file's values (`nameType`). -/
def valueDecl? (file : File) (scope : Scope) (name : String) : Option (String × Name) :=
  match scope.find? (·.1 == name) with
  | some (_, type, decl) => some (type, decl)
  | none => (file.values.find? (·.name.text == name)).map fun v => (v.type.text, v.name)

/-- Parts written after a name, `x` in `p.x`, from a value of this type. -/
def partUses (file : File) : String → List Name → List Occurrence
  | _, [] => []
  | type, part :: parts =>
    match file.typeNamed? type with
    | some { body := .parts ps, .. } =>
      match ps.find? (·.name.text == part.text) with
      | some p => ⟨part, some p.name, p.type.text⟩ :: partUses file p.type.text parts
      | none => []
    | _ => []

/-- Text as written, from what it holds: in quotes, with a quote, a backslash, a line break
and a tab escaped. A tab written as itself is written back as `\t`, one character
longer, so hover over it reaches one character past its closing quote. -/
def textWritten (text : String) : String :=
  let escape : Char → String
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\t' => "\\t"
    | c => c.toString
  "\"" ++ String.join (text.toList.map escape) ++ "\""

/-- A function's name as written: `doubled`, for the type's function `Money.doubled`. -/
def FnDecl.written (f : FnDecl) : Name := ⟨f.short, f.name.position⟩

mutual
/-- The names in a value that must have the type `expected`, `""` when any type
may be written there. -/
def valueUses (file : File) (scope : Scope) : Value → String → List Occurrence
  | .decimal digits position, expected =>
    if expected.isEmpty then [] else [⟨⟨digits, position⟩, none, expected⟩]
  | .number digits position, expected =>
    if expected.isEmpty then [] else [⟨⟨digits, position⟩, none, expected⟩]
  | .text text position, expected =>
    if expected.isEmpty then [] else [⟨⟨textWritten text, position⟩, none, expected⟩]
  | .parts fields _, expected =>
    match file.typeNamed? expected with
    | some { body := .parts ps, .. } => fieldUses file scope fields ps
    | _ => fieldUses file scope fields []
  | .tag tag fields, expected =>
    match choiceOf? file expected tag.text with
    | some choice => ⟨tag, some choice.tag, expected⟩ :: fieldUses file scope fields choice.parts
    | none => fieldUses file scope fields []
  | .path head parts, expected =>
    match parts, choiceOf? file expected head.text with
    | [], some choice => [⟨head, some choice.tag, expected⟩]
    | _, _ =>
      match valueDecl? file scope head.text with
      | some (type, decl) => ⟨head, some decl, type⟩ :: partUses file type parts
      | none => []
  | .binary sym left right, expected =>
    valueUses file scope left expected ++ opUse file expected sym ++
      valueUses file scope right expected
  | .call fn arguments, _ | .matchCall fn arguments _ _, _ =>
    match file.fnNamed? fn.text with
    | some f => ⟨fn, some f.name, ""⟩ :: argUses file scope arguments f.params
    | none => argUses file scope arguments []
  | .range left right _, expected =>
    let item := (file.rangeItem? expected).getD ""
    valueUses file scope left item ++ valueUses file scope right item
  | .list items _, expected => itemUses file scope items ((file.listItem? expected).getD "")
  | .listAppend target item name receiver, _ =>
    let declaration := (file.fnNamed? (methodKey receiver name.text)).map FnDecl.written
    let call : Occurrence := ⟨name, declaration, ""⟩
    (if name.text == appendName then call :: valueUses file scope target receiver
      else valueUses file scope target receiver ++ [call]) ++
      valueUses file scope item ((file.listItem? receiver).getD "")
  | .method target fn arguments receiver, _ =>
    match file.fnNamed? (methodKey receiver fn.text) with
    | some f =>
      valueUses file scope target "" ++ ⟨fn, some f.written, ""⟩ :: argUses file scope arguments (f.params.drop 1)
    | none => valueUses file scope target "" ++ argUses file scope arguments []
  | .forValue _ collection collectionType _ initial _ _, expected =>
    valueUses file scope collection collectionType ++ valueUses file scope initial expected
  | .ifValue .., _ => []
  | .convert _ value, _ => valueUses file scope value ""
  | .matchValue subject rest _ _, _ =>
    match valueDecl? file scope subject.text with
    | some (type, decl) => ⟨subject, some decl, type⟩ :: partUses file type rest
    | none => []

/-- The names in a list's items, each against the item type. -/
def itemUses (file : File) (scope : Scope) : List Value → String → List Occurrence
  | [], _ => []
  | value :: values, type => valueUses file scope value type ++ itemUses file scope values type

/-- The names in parts given against the parts declared, matched by name. -/
def fieldUses (file : File) (scope : Scope) :
    List (Name × Value) → List PartDecl → List Occurrence
  | [], _ => []
  | (given, value) :: fields, declared =>
    match declared.find? (·.name.text == given.text) with
    | some p =>
      ⟨given, some p.name, p.type.text⟩ :: valueUses file scope value p.type.text ++
        fieldUses file scope fields declared
    | none => valueUses file scope value "" ++ fieldUses file scope fields declared

/-- The names in a call's values, each against its parameter. -/
def argUses (file : File) (scope : Scope) : List Value → List ParamDecl → List Occurrence
  | [], _ => []
  | value :: values, p :: ps => valueUses file scope value p.type.text ++ argUses file scope values ps
  | value :: values, [] => valueUses file scope value "" ++ argUses file scope values []
end

/-- The names in a part declaration: its own name, and its type. -/
def partDeclNames (file : File) (p : PartDecl) : List Occurrence :=
  ⟨p.name, some p.name, p.type.text⟩ :: typeUse file p.type

/-- The names in a function's steps and its `return`, each step's value in the
scope of its parameters and the values declared before it. -/
def stepNames (file : File) (result : String) (returnValue : Value) : Scope → List Step → List Occurrence
  | scope, [] => valueUses file scope returnValue result
  | scope, .bind name type value :: steps =>
    let written := if type.isBuiltin then [] else ⟨name, some name, type.text⟩ :: typeUse file type
    written ++ valueUses file scope value type.text ++
      stepNames file result returnValue ((name.text, type.text, name) :: scope) steps
  | scope, .call contract operation arguments :: steps =>
    contractUse file contract ++ operationUse file contract operation ++
      arguments.flatMap (valueUses file scope · "") ++ stepNames file result returnValue scope steps
  | scope, .ask name type contract operation arguments :: steps =>
    ⟨name, some name, type.text⟩ :: typeUse file type ++ contractUse file contract ++
      operationUse file contract operation ++ arguments.flatMap (valueUses file scope · "") ++
      stepNames file result returnValue ((name.text, type.text, name) :: scope) steps

/-- The names in a test's lines, each value in the scope of the values before it. -/
def testLineNames (file : File) : Scope → List TestLine → List Occurrence
  | _, [] => []
  | scope, .bind name type value :: lines =>
    ⟨name, some name, type.text⟩ :: typeUse file type ++ valueUses file scope value type.text ++
      testLineNames file ((name.text, type.text, name) :: scope) lines
  | scope, .run fn arguments :: lines =>
    (match file.fnNamed? fn.text with
      | some f => ⟨fn, some f.name, ""⟩ :: argUses file scope arguments f.params
      | none => argUses file scope arguments []) ++ testLineNames file scope lines
  | scope, .answer contract operation arguments value :: lines =>
    contractUse file contract ++ operationUse file contract operation ++
      (match (file.contractNamed? contract.text).bind (·.opNamed? operation.text) with
        | some o => argUses file scope arguments o.params ++ valueUses file scope value o.result.text
        | none => argUses file scope arguments [] ++ valueUses file scope value "") ++
      testLineNames file scope lines

/-- The names in a type declaration. -/
def typeDeclNames (file : File) (t : TypeDecl) : List Occurrence :=
  ⟨t.name, some t.name, ""⟩ :: match t.body with
    | .stored r => typeUse file r
    | .parts ps => ps.flatMap (partDeclNames file)
    | .choices cs =>
      cs.flatMap fun c => ⟨c.tag, some c.tag, t.name.text⟩ :: c.parts.flatMap (partDeclNames file)
    | .list item _ =>
      match t.mapItems with
      | some (key, value) => typeUse file key ++ typeUse file value
      | none => typeUse file item
    | .range item => typeUse file item

/-- The names in an operation a platform declares. -/
def opDeclNames (file : File) (o : ContractOpDecl) : List Occurrence :=
  ⟨o.name, some o.name, ""⟩ :: (o.params.flatMap fun p =>
    ⟨p.name, some p.name, p.type.text⟩ :: typeUse file p.type) ++ typeUse file o.result

/-- The subject of requires refers to the parameter. The result of ensures
has the return type and no renamable declaration, even for a parameter named result. -/
def clauseNames (file : File) (f : FnDecl) : List Occurrence :=
  let pre : List Occurrence := f.pre.flatMap fun c =>
    match f.params.find? (·.name.text == c.subject.text) with
    | some p =>
      [⟨c.subject, some p.name, p.type.text⟩, ⟨⟨c.literal, c.position⟩, none, p.type.text⟩] ++
        c.offsets.map (fun o => ⟨o.amount, none, p.type.text⟩)
    | none => []
  let post : List Occurrence := f.post.flatMap fun c =>
      [⟨c.subject, none, f.result.text⟩] ++
      (match c.parameter with
       | some name =>
         match f.params.find? (·.name.text == name.text) with
         | some param =>
           [⟨name, some param.name, param.type.text⟩] ++
             (match c.fields with
              | some (out, input) => partUses file f.result.text [out] ++ partUses file param.type.text [input]
              | none => [])
         | none => []
       | none => [⟨⟨c.literal, c.position⟩, none, f.result.text⟩]) ++
        c.offsets.map (fun o => ⟨o.amount, none, f.result.text⟩) ++
        (match c.addend with
         | some (.literal written) =>
           let ty := c.fields.bind fun (out, _) => followParts file f.result.text [out]
           [⟨written, none, ty.getD ""⟩]
         | some (.parameter written) =>
           (f.params.find? (·.name.text == written.text)).toList.map fun param =>
             ⟨written, some param.name, param.type.text⟩
         | none => [])
  pre ++ post

/-- The names in one declaration. -/
def declNames (file : File) : Decl → List Occurrence
  | .type t => typeDeclNames file t
  | .platform p =>
    ⟨p.name, some p.name, ""⟩ :: p.items.flatMap fun
      | .type _ t => typeDeclNames file t
      | .op o => opDeclNames file o
  | .value v =>
    ⟨v.name, some v.name, v.type.text⟩ :: typeUse file v.type ++ valueUses file [] v.value v.type.text
  | .op d =>
    typeUse file d.type ++ d.symbols.flatMap (opUse file d.type.text) ++ match d.form with
      | .short _ => []
      | .defined _ left right body =>
        [⟨left, some left, d.type.text⟩, ⟨right, some right, d.type.text⟩] ++
          valueUses file [(right.text, d.type.text, right), (left.text, d.type.text, left)] body
            d.type.text
  | .fn f =>
    ⟨f.written, some f.written, ""⟩ :: typeUse file f.result ++
      f.params.flatMap (fun p => ⟨p.name, some p.name, p.type.text⟩ :: typeUse file p.type) ++
      f.needs.flatMap (contractUse file) ++ clauseNames file f ++
      stepNames file f.result.text f.returnValue
        (f.params.reverse.map fun p => (p.name.text, p.type.text, p.name)) f.steps
  | .test t => ⟨t.name, some t.name, ""⟩ :: testLineNames file [] t.lines

/-- Every name in the file that has a declaration, in it or in the language, and
every number with a type, each with what it refers to and its type. -/
def File.occurrences (file : File) : List Occurrence :=
  file.decls.flatMap (declNames file)

/-- Whether a position is within a name as written: on its line, from its first
character to its last. -/
def Name.covers (name : Name) (at_ : Position) : Bool :=
  name.position.line == at_.line && name.position.column ≤ at_.column &&
    at_.column < name.position.column + name.text.length

/-- The occurrence of the name at a position, if there is one. -/
def File.occurrenceAt? (file : File) (at_ : Position) : Option Occurrence :=
  file.occurrences.find? (·.name.covers at_)

/-- Every name that refers to the same declaration as the name at a position, the
declaration included when it is in the file: their places, in the order they are
written. Nothing off a name, or on a number. -/
def File.relatedNames (file : File) (at_ : Position) : List Name :=
  match file.occurrenceAt? at_ with
  | none => []
  | some { decl := none, .. } => []
  | some { decl := some decl, .. } =>
    let names := (file.occurrences.filter (·.decl == some decl)).map (·.name)
    let unique := names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []
    unique.mergeSort fun a b =>
      a.position.line < b.position.line ||
        (a.position.line == b.position.line && a.position.column ≤ b.position.column)

/-- The places of `relatedNames`. -/
def File.related (file : File) (at_ : Position) : List Position :=
  (file.relatedNames at_).map (·.position)

/-- The declaration of the type of what is at a position, when the file declares
that type: for a value, a number or text, its type's; nothing for a type itself, or
a built-in type. -/
def File.typeDeclarationAt? (file : File) (at_ : Position) : Option Name :=
  match file.occurrenceAt? at_ with
  | some o =>
    if o.type.isEmpty then none
    else (file.types.find? (·.name.text == o.type)).map (·.name)
  | none => none

end Buttermilk
