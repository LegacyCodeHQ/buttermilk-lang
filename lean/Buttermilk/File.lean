import Buttermilk.Type
import Buttermilk.Value

/-!
# Files

A file is its declarations, types and values, in the order they are written.
-/

namespace Buttermilk

-- #region file
/-- A top-level declaration. -/
inductive Decl where
  | type (decl : TypeDecl)
  | value (decl : ValueDecl)
  deriving Repr

/-- A Buttermilk file: its declarations, in order. -/
structure File where
  decls : List Decl
  deriving Repr

/-- The file's type declarations, in order. -/
def File.types (file : File) : List TypeDecl :=
  file.decls.filterMap fun | .type t => some t | .value _ => none

/-- The file's value declarations, in order. -/
def File.values (file : File) : List ValueDecl :=
  file.decls.filterMap fun | .value v => some v | .type _ => none

/-- The first type declared with this name, if any. -/
def File.typeNamed? (file : File) (name : String) : Option TypeDecl :=
  file.types.find? (·.name.text == name)
-- #endregion file

-- #region shape
/-- What a file means, apart from positions: each declaration's name and
representation, in order. Formatting moves text, so it changes positions and must
change nothing else. (While only `type Name: primitive` can be read, this is its
whole meaning; it grows with the syntax.) -/
def File.shape (file : File) : List (String × String) :=
  file.decls.filterMap fun
    | .type { name, body := .stored representation } => some (name.text, representation.text)
    | _ => none
-- #endregion shape

end Buttermilk
