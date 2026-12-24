/-!
# Primitives

The primitives a type can be stored as: `int` and `long`, as in Java (notebook:
primitives/integers), `double`, IEEE 754 binary64, and `string`, text (notebook: primitives/strings).
-/

namespace Buttermilk

-- #region primitive
/-- A primitive: a value the machine holds directly. -/
inductive Primitive where
  /-- A signed 32-bit integer, `-2147483648` to `2147483647`, as Java's `int`. -/
  | int
  /-- A signed 64-bit integer, as Java's `long`. -/
  | long
  | double
  /-- Text: an immutable sequence of Unicode characters. -/
  | string
  deriving DecidableEq, Repr
-- #endregion primitive

-- #region primitive-name
/-- How a primitive is written. -/
def Primitive.name : Primitive → String
  | .int => "int"
  | .double => "double"
  | .long => "long"
  | .string => "string"

/-- The primitive a word names, if it names one. -/
def Primitive.ofName? : String → Option Primitive
  | "int" => some .int
  | "double" => some .double
  | "long" => some .long
  | "string" => some .string
  | _ => none
-- #endregion primitive-name

end Buttermilk
