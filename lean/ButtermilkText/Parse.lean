import ButtermilkText.ReadCst
import ButtermilkText.ToAst

/-!
# Reading a file

Text to a `File` (notebook: reference/types), through the CST: the text is read into
a CST, which keeps every character, and the AST is derived from it. The parser reads
only the shape `type Name: representation`; whether a name or representation is
allowed is the checker's to decide. When the text does not have that shape, it gives
a typed error (notebook: reference/errors).
-/

namespace ButtermilkText

open Buttermilk

-- #region parse
/-- Read a file's text into its declarations. -/
def parse (text : String) : Except Error File :=
  (readCst text).map Cst.toAst
-- #endregion parse

end ButtermilkText
