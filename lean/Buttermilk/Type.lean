import Buttermilk.Primitive
import Buttermilk.Position

/-!
# Type declarations

`type Celsius: u8` as the parser reads it (notebook: reference/types). The name and
the representation are kept as written; whether they are allowed (T1, T3) is the
checker's to decide.
-/

namespace Buttermilk

-- #region type-decl
/-- A type declaration, `type name: representation`, as written. -/
structure TypeDecl where
  /-- The new type's name, such as `Celsius`. -/
  name : String
  /-- Where the name starts. -/
  namePosition : Position
  /-- The word after `:`, such as `u8`. -/
  representation : String
  /-- Where the representation starts. -/
  representationPosition : Position
  deriving DecidableEq, Repr
-- #endregion type-decl

end Buttermilk
