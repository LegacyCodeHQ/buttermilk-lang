/-!
# Primitives

The primitives a type can be stored as: `int`, as Java's `int` (notebook:
primitives/integers), and `string`, text (notebook: primitives/strings).
-/

namespace Buttermilk

-- #region primitive
/-- A primitive: a value the machine holds directly. -/
inductive Primitive where
  /-- A signed 32-bit integer, `-2147483648` to `2147483647`, as Java's `int`. -/
  | int
  /-- Text: an immutable sequence of Unicode characters. -/
  | string
  deriving DecidableEq, Repr
-- #endregion primitive

-- #region primitive-name
/-- How a primitive is written. -/
def Primitive.name : Primitive → String
  | .int => "int"
  | .string => "string"

/-- The primitive a word names, if it names one. -/
def Primitive.ofName? : String → Option Primitive
  | "int" => some .int
  | "string" => some .string
  | _ => none
-- #endregion primitive-name

end Buttermilk
