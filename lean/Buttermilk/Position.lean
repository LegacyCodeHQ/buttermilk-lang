/-!
# Positions

A place in a file's text.
-/

namespace Buttermilk

-- #region position
/-- A place in the text: its line and column, both counted from 1. -/
structure Position where
  line : Nat
  column : Nat
  deriving DecidableEq, Repr
-- #endregion position

end Buttermilk
