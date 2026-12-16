import Buttermilk.File
import Buttermilk.Valid

/-!
# Names and what they refer to

Every name in a file, each with the declaration it refers to (notebook:
reference/editors). A use refers to a declaration by the rules the checker
applies (`fitErrors`, `nameType`, `choiceOf?` and `stepsErrors` in Check.lean):

- a type, to the first `type` declared with that name;
- a value's head, to a parameter of the `op` it is in or a value `main` declared
  before it, or else to a value declared with `let`; else, alone where a value of a
  type with choices is expected, to that type's choice;
- a tag with parts, to the choice of the expected type;
- a part in a value, to the part of that name the value's type declares.

A declaration refers to itself. A primitive, a built-in type, a service and its
operations have no declaration in the file, and a name the checker does not
resolve refers to nothing: none of them is listed.
-/

namespace Buttermilk

/-- A name as written, and the declaration it refers to. -/
structure Occurrence where
  name : Name
  decl : Name
  deriving Repr

/-- The names in scope for a value, newest first: each with its type and where it
is declared. -/
abbrev Scope := List (String × String × Name)

/-- The first type declared in the file with this name. Built-in types are
declared by no line, so they are not found. -/
def File.declaredType? (file : File) (name : String) : Option TypeDecl :=
  file.types.find? (·.name.text == name)

/-- A use of a type, if the file declares it. -/
def typeUse (file : File) (name : Name) : List Occurrence :=
  match file.declaredType? name.text with
  | some t => [⟨name, t.name⟩]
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
      | some p => ⟨part, p.name⟩ :: partUses file p.type.text parts
      | none => []
    | _ => []

mutual
/-- The names in a value that must have the type `expected`. -/
def valueUses (file : File) (scope : Scope) : Value → String → List Occurrence
  | .number .., _ => []
  | .parts fields _, expected =>
    match file.typeNamed? expected with
    | some { body := .parts ps, .. } => fieldUses file scope fields ps
    | _ => fieldUses file scope fields []
  | .tag tag fields, expected =>
    match choiceOf? file expected tag.text with
    | some choice => ⟨tag, choice.tag⟩ :: fieldUses file scope fields choice.parts
    | none => fieldUses file scope fields []
  | .path head parts, expected =>
    match valueDecl? file scope head.text with
    | some (type, decl) => ⟨head, decl⟩ :: partUses file type parts
    | none =>
      match parts, choiceOf? file expected head.text with
      | [], some choice => [⟨head, choice.tag⟩]
      | _, _ => []
  | .binary _ left right, expected =>
    valueUses file scope left expected ++ valueUses file scope right expected

/-- The names in parts given against the parts declared, matched by name. -/
def fieldUses (file : File) (scope : Scope) :
    List (Name × Value) → List PartDecl → List Occurrence
  | [], _ => []
  | (given, value) :: fields, declared =>
    match declared.find? (·.name.text == given.text) with
    | some p => ⟨given, p.name⟩ :: valueUses file scope value p.type.text ++ fieldUses file scope fields declared
    | none => valueUses file scope value "" ++ fieldUses file scope fields declared
end

/-- The names in a part declaration: its own name, and its type. -/
def partDeclNames (file : File) (p : PartDecl) : List Occurrence :=
  ⟨p.name, p.name⟩ :: typeUse file p.type

/-- The names in `main`'s steps and its `return`, each step's value in the scope of
the values declared before it. -/
def stepNames (file : File) (returnValue : Value) : Scope → List Step → List Occurrence
  | scope, [] => valueUses file scope returnValue "ExitCode"
  | scope, .bind name type value :: steps =>
    ⟨name, name⟩ :: typeUse file type ++ valueUses file scope value type.text ++
      stepNames file returnValue ((name.text, type.text, name) :: scope) steps
  | scope, .call _ _ argument :: steps =>
    valueUses file scope argument "" ++ stepNames file returnValue scope steps

/-- The names in one declaration. -/
def declNames (file : File) : Decl → List Occurrence
  | .type t =>
    ⟨t.name, t.name⟩ :: match t.body with
      | .stored r => typeUse file r
      | .parts ps => ps.flatMap (partDeclNames file)
      | .choices cs => cs.flatMap fun c => ⟨c.tag, c.tag⟩ :: c.parts.flatMap (partDeclNames file)
  | .value v => ⟨v.name, v.name⟩ :: typeUse file v.type ++ valueUses file [] v.value v.type.text
  | .op d =>
    typeUse file d.type ++ match d.form with
      | .short _ => []
      | .defined _ left right body =>
        [⟨left, left⟩, ⟨right, right⟩] ++
          valueUses file [(right.text, d.type.text, right), (left.text, d.type.text, left)] body
            d.type.text
  | .main m => ⟨m.name, m.name⟩ :: typeUse file m.result ++ stepNames file m.returnValue [] m.steps

/-- Every name in the file that has a declaration in it, with that declaration. -/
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
declaration included: its places, in the order they are written. Nothing off a
name, or on a name with no declaration in the file. -/
def File.relatedNames (file : File) (at_ : Position) : List Name :=
  match file.occurrenceAt? at_ with
  | none => []
  | some o =>
    let names := (file.occurrences.filter (·.decl == o.decl)).map (·.name)
    let unique := names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []
    unique.mergeSort fun a b =>
      a.position.line < b.position.line ||
        (a.position.line == b.position.line && a.position.column ≤ b.position.column)

/-- The places of `relatedNames`. -/
def File.related (file : File) (at_ : Position) : List Position :=
  (file.relatedNames at_).map (·.position)

end Buttermilk
