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

end Buttermilk
