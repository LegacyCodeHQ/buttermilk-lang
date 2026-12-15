import Buttermilk.File

/-!
# Valid files

What the language accepts, stated as the rules in the notebook (reference/types),
apart from how the checker computes it. `check_eq_nil_iff` in `Buttermilk/Check.lean`
proves the checker accepts exactly these files.
-/

namespace Buttermilk

-- #region valid
/-- An uppercase ASCII letter, `A` to `Z`. -/
def IsAsciiUpper (c : Char) : Prop := 'A' ≤ c ∧ c ≤ 'Z'

/-- An ASCII letter or digit: `A` to `Z`, `a` to `z`, or `0` to `9`. -/
def IsAsciiLetterOrDigit (c : Char) : Prop :=
  ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9')

/-- T3: a type name starts with an uppercase ASCII letter, then has only ASCII
letters and digits. -/
def ValidTypeName (name : String) : Prop :=
  ∃ first rest, name.toList = first :: rest ∧
    IsAsciiUpper first ∧ ∀ c ∈ rest, IsAsciiLetterOrDigit c

/-- T1 and T3 for one declaration: a valid name, stored as `u8`, the only primitive
so far. -/
def ValidDecl (decl : TypeDecl) : Prop :=
  ValidTypeName decl.name ∧ decl.representation = "u8"

/-- A file is valid when every declaration in it is, and no two declarations have the
same name (T4). Names are compared exactly, so `Celsius` and `CELSIUS` differ. -/
def Valid (file : File) : Prop :=
  (∀ decl ∈ file.decls, ValidDecl decl) ∧ (file.decls.map TypeDecl.name).Nodup
-- #endregion valid

end Buttermilk
