/-!
# Primitives

The primitives a type can be stored as. The specification starts with `int` alone,
as Java's `int`; each other primitive is added after it (notebook:
primitives/integers).
-/

namespace Buttermilk

-- #region primitive
/-- A primitive: a value the machine holds directly. -/
inductive Primitive where
  /-- A signed 32-bit integer, `-2147483648` to `2147483647`, as Java's `int`. -/
  | int
  deriving DecidableEq, Repr
-- #endregion primitive

-- #region primitive-name
/-- How a primitive is written. -/
def Primitive.name : Primitive → String
  | .int => "int"

/-- The primitive a word names, if it names one. -/
def Primitive.ofName? : String → Option Primitive
  | "int" => some .int
  | _ => none
-- #endregion primitive-name

end Buttermilk
