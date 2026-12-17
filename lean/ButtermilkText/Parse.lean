import ButtermilkText.ToAst
import Buttermilk.Resolve

/-!
# Reading a file

Text to a `File`, through the CST: the text is read into a CST, which keeps every
character, and the AST is derived from it. The parser reads only shape; whether a
name, type or value is allowed is the checker's to decide. When the text does not
have the shape, it gives a typed error (notebook: reference/errors).
-/

namespace ButtermilkText

open Buttermilk

-- #region parse
/-- Read a file's text into its declarations. -/
def parse (text : String) : Except Error File :=
  (readCst text).map Cst.toAst
-- #endregion parse

/-- Read a program's text, as `parse` does, with each call of a type's function given
the type of the value it is called on (`File.resolve`): what the checker, the
evaluator and the IR read. `parse` alone is what the formatter keeps. -/
def parseProgram (text : String) : Except Error File :=
  (parse text).map File.resolve

end ButtermilkText
