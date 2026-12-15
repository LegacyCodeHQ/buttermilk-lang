/-!
# Primitives

The primitives a type can be stored as. The specification starts with `u8` alone;
each other primitive is added after it (notebook: reference/types).
-/

namespace Buttermilk

-- #region primitive
/-- A primitive: a value the machine holds directly. -/
inductive Primitive where
  /-- An unsigned 8-bit integer, `0` to `255`. -/
  | u8
  deriving DecidableEq, Repr
-- #endregion primitive

-- #region primitive-name
/-- How a primitive is written. -/
def Primitive.name : Primitive → String
  | .u8 => "u8"

/-- The primitive a word names, if it names one. -/
def Primitive.ofName? : String → Option Primitive
  | "u8" => some .u8
  | _ => none
-- #endregion primitive-name

end Buttermilk
