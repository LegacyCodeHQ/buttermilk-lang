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

/-- A name that follows T3, made from a refused one for its fix: only its ASCII
letters and digits, without leading digits, with the first letter uppercase. -/
def suggestTypeName (name : String) : String :=
  match (name.toList.filter Char.isAlphanum).dropWhile Char.isDigit with
  | first :: rest => String.ofList (first.toUpper :: rest)
  | [] => "Celsius"

-- #region check
/-- The errors in one declaration: T3 for its name, then T1 for its representation. -/
def checkDecl (decl : TypeDecl) : List Error :=
  let nameErrors : List Error :=
    if isTypeName decl.name then []
    else [{
      id := .T3
      message := "a type name must start with an uppercase ASCII letter and have only ASCII letters and digits"
      position := decl.namePosition
      found := .text decl.name
      fix := s!"type {suggestTypeName decl.name}: {decl.representation}" }]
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
