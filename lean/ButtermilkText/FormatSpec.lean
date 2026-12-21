import ButtermilkText.Parse
import ButtermilkText.PlatformOrder

/-!
# What formatting promises

The four promises on the notebook's Formatting page, stated before the code they are
about. Each is a statement over any CST type and any functions: reading text into a
CST, writing a CST back as text, deriving the AST from a CST, and formatting. The
CST and its functions come later, and each promise is then proved of them.
-/

namespace ButtermilkText

open Buttermilk

-- #region promises
/-- Lossless: a CST written back as text, unformatted, is exactly the text it was
read from. -/
def Lossless {Cst : Type} (read : String → Except Error Cst) (write : Cst → String) : Prop :=
  ∀ text cst, read text = .ok cst → write cst = text

/-- Same AST: the AST derived from the CST is the one the parser gives, and text
the parser refuses, the CST refuses with the same error. -/
def SameAst {Cst : Type} (read : String → Except Error Cst) (toAst : Cst → File) : Prop :=
  ∀ text, (read text).map toAst = parse text

/-- Meaning kept: formatted text reads, and means what the original meant, apart
from positions and the order of a platform's members: once each platform's
members are in groups, the two are the same. -/
def MeaningKept (format : String → Except Error String) : Prop :=
  ∀ text formatted, format text = .ok formatted →
    ∃ before after, parse text = .ok before ∧ parse formatted = .ok after ∧
      after.erase.grouped = before.erase.grouped

/-- Idempotent: formatting formatted text changes nothing. -/
def Idempotent (format : String → Except Error String) : Prop :=
  ∀ text formatted, format text = .ok formatted → format formatted = .ok formatted
-- #endregion promises

end ButtermilkText
