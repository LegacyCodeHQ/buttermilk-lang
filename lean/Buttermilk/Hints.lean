import Buttermilk.File
import Buttermilk.Valid
import Buttermilk.Names

/-!
# Inlay hints

What a value written bare leaves out, for an editor to show beside it (notebook:
reference/editors):

- before a value given to a call, a type's function's included, the parameter's
  name, unless the value is written as exactly that name;
- after a number or text in a list, that `return` gives, or after `returns` in a
  test, its type.

Each value is read against the type expected there, by the rules `Names.lean`
follows, so a hint names what the checker reads. A number or text whose type is
written next to it, or that a part's name labels, takes no hint.
-/

namespace Buttermilk

/-- What a hint says: a value's type, or the parameter a value is given to. -/
inductive HintKind where
  | type
  | parameter
  deriving Repr, BEq

/-- A hint: where it goes, and what it says. -/
structure Hint where
  position : Position
  label : String
  kind : HintKind
  deriving Repr, BEq

/-- After a number or text, its type; nothing for any other value, or where no type
is expected. -/
def literalHint : Value → String → List Hint
  | .decimal digits p, type =>
    if type.isEmpty then [] else [⟨{ p with column := p.column + digits.length }, s!": {type}", .type⟩]
  | .number digits p, type =>
    if type.isEmpty then [] else [⟨{ p with column := p.column + digits.length }, s!": {type}", .type⟩]
  | .text text p, type =>
    if type.isEmpty then []
    else [⟨{ p with column := p.column + (textWritten text).length }, s!": {type}", .type⟩]
  | _, _ => []

/-- Whether a value is written as exactly this name, `request`. -/
def Value.isName : Value → String → Bool
  | .path n [], name => n.text == name
  | _, _ => false

mutual
/-- The hints inside a value that must have the type `expected`, `""` when any type
may be written there. -/
def valueHints (file : File) : Value → String → List Hint
  | .parts fields _, expected =>
    match file.typeNamed? expected with
    | some { body := .parts ps, .. } => fieldHints file fields ps
    | _ => fieldHints file fields []
  | .tag tag fields, expected =>
    match choiceOf? file expected tag.text with
    | some choice => fieldHints file fields choice.parts
    | none => fieldHints file fields []
  | .binary _ left right, expected => valueHints file left expected ++ valueHints file right expected
  | .call fn arguments, _ => argHints file arguments ((file.fnNamed? fn.text).map (·.params) |>.getD [])
  | .range left right _, expected =>
    let item := (file.rangeItem? expected).getD ""
    valueHints file left item ++ valueHints file right item
  | .list items _, expected => itemHints file items ((file.listItem? expected).getD "")
  | .listAppend target item _ receiver, _ =>
    valueHints file target receiver ++ valueHints file item ((file.listItem? receiver).getD "")
  | .method target fn arguments receiver, _ =>
    valueHints file target "" ++
      argHints file arguments
        (((file.fnNamed? (methodKey receiver fn.text)).map (·.params.drop 1)).getD [])
  | _, _ => []

/-- The hints in a list's items: each number or text's type, and those inside. -/
def itemHints (file : File) : List Value → String → List Hint
  | [], _ => []
  | value :: values, type =>
    literalHint value type ++ valueHints file value type ++ itemHints file values type

/-- The hints in parts given, each against the part declared with its name. -/
def fieldHints (file : File) : List (Name × Value) → List PartDecl → List Hint
  | [], _ => []
  | (given, value) :: fields, declared =>
    valueHints file value ((declared.find? (·.name.text == given.text)).map (·.type.text) |>.getD "") ++
      fieldHints file fields declared

/-- The hints in a call's values: each parameter's name, and those inside. -/
def argHints (file : File) : List Value → List ParamDecl → List Hint
  | [], _ => []
  | value :: values, p :: ps =>
    (if value.isName p.name.text then [] else [⟨value.position, s!"{p.name.text}:", .parameter⟩]) ++
      valueHints file value p.type.text ++ argHints file values ps
  | value :: values, [] => valueHints file value "" ++ argHints file values []
end

/-- The platform operation a call names, if the file declares it. -/
def opCalled? (file : File) (platform operation : Name) : Option ContractOpDecl :=
  (file.contractNamed? platform.text).bind (·.opNamed? operation.text)

/-- The hints in a function's step. -/
def stepHints (file : File) : Step → List Hint
  | .bind _ type value => valueHints file value type.text
  | .call platform operation arguments | .ask _ _ platform operation arguments =>
    argHints file arguments (((opCalled? file platform operation).map (·.params)).getD [])

/-- The hints in a test's line. -/
def testLineHints (file : File) : TestLine → List Hint
  | .bind _ type value => valueHints file value type.text
  | .run fn arguments => argHints file arguments ((file.fnNamed? fn.text).map (·.params) |>.getD [])
  | .answer platform operation arguments value =>
    match opCalled? file platform operation with
    | some o =>
      argHints file arguments o.params ++ literalHint value o.result.text ++
        valueHints file value o.result.text
    | none => argHints file arguments [] ++ valueHints file value ""

/-- The hints in one declaration. -/
def declHints (file : File) : Decl → List Hint
  | .value v => valueHints file v.value v.type.text
  | .op d =>
    match d.form with
    | .defined _ _ _ body => valueHints file body d.type.text
    | .short _ => []
  | .fn f =>
    f.steps.flatMap (stepHints file) ++ literalHint f.returnValue f.result.text ++
      valueHints file f.returnValue f.result.text
  | .test t => t.lines.flatMap (testLineHints file)
  | .type _ | .platform _ => []

/-- Every inlay hint in the file, in the order its declarations are written. -/
def File.inlayHints (file : File) : List Hint :=
  file.decls.flatMap (declHints file)

end Buttermilk
