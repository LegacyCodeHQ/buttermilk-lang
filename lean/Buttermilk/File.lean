import Buttermilk.Type

/-!
# Files

A file is its type declarations, in the order they are written.
-/

namespace Buttermilk

-- #region file
/-- A Buttermilk file: its declarations, in order. -/
structure File where
  decls : List TypeDecl
  deriving DecidableEq, Repr
-- #endregion file

-- #region shape
/-- What a file means, apart from positions: each declaration's name and
representation, in order. Formatting moves text, so it changes positions and must
change nothing else. -/
def File.shape (file : File) : List (String × String) :=
  file.decls.map fun decl => (decl.name, decl.representation)
-- #endregion shape

end Buttermilk
