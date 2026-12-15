import Buttermilk.File
import Buttermilk.Error

/-!
# Checking a file

Which declarations the language accepts (notebook: reference/types): T1 and T3.
-/

namespace Buttermilk

-- #region type-name
/-- T3: a type name starts with an uppercase ASCII letter, then has only ASCII
letters and digits. -/
def isTypeName (name : String) : Bool :=
  match name.toList with
  | first :: rest => first.isUpper && rest.all Char.isAlphanum
  | [] => false
-- #endregion type-name

/-- The first character that breaks T3, and its index in the name. None means the
name follows T3. -/
def typeNameBreak? (name : String) : Option (Nat × Char) :=
  match name.toList with
  | [] => none
  | first :: rest =>
    if !first.isUpper then some (0, first)
    else
      match (rest.zipIdx 1).find? (fun (c, _) => !c.isAlphanum) with
      | some (c, i) => some (i, c)
      | none => none

/-- The T3 error for a name: at the name, naming the character that breaks the rule. -/
def typeNameError? (name : String) (position : Position) : Option Error :=
  (typeNameBreak? name).map fun (index, character) =>
    if index == 0 then {
      id := .T3
      message := "a type name must start with an uppercase letter"
      position
      found := .within character name
      fix := "a name starting with A–Z" }
    else {
      id := .T3
      message := s!"`{character}` is not an ASCII letter or digit"
      position
      found := .within character name
      fix := "a name with only ASCII letters and digits" }

-- #region check
/-- The errors in one declaration: T3 for its name, then T1 for its representation. -/
def checkDecl (decl : TypeDecl) : List Error :=
  let nameErrors : List Error := (typeNameError? decl.name decl.namePosition).toList
  let representationErrors : List Error :=
    match Primitive.ofName? decl.representation with
    | some _ => []
    | none => [{
      id := .T1
      message := "a type must be stored as a primitive"
      position := decl.representationPosition
      found := .text decl.representation
      fix := s!"type {decl.name}: u8" }]
  nameErrors ++ representationErrors

/-- The errors in a file, in the order they are written. None means it is accepted. -/
def check (file : File) : List Error :=
  file.decls.flatMap checkDecl
-- #endregion check

end Buttermilk
