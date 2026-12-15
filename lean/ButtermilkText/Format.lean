import ButtermilkText.ReadCst
import ButtermilkText.ToAst

/-!
# Formatting

Text to its canonical layout (notebook: reference/formatting). The text is read into
a CST, and the CST is written back with the layout's whitespace in place of the
whitespace that was written:

| Rule | Layout                                      |
| ---- | ------------------------------------------- |
| F1   | One space after `type`                      |
| F2   | No space before `:`, and one space after it |
| F3   | One declaration per line                    |
| F4   | The file ends with a single newline         |

Text that cannot be read is not formatted; formatting gives its reading error.
-/

namespace ButtermilkText

open Buttermilk

-- #region format
/-- One declaration in the layout: `type Name: representation` (F1, F2). -/
def layoutDecl : Cst → Option String
  | .node .typeDecl children => do
    let (name, _) ← tokenOf .name children
    let (representation, _) ← tokenOf .representation children
    pure ("type" ++ " " ++ name ++ ":" ++ " " ++ representation)
  | _ => none

/-- A file's CST in the layout: each declaration on its own line, each line ending in
a newline (F3, F4). A file with no declarations is empty. -/
def Cst.layout : Cst → String
  | .node .file children => String.join ((children.filterMap layoutDecl).map (· ++ "\n"))
  | _ => ""

/-- Format a file's text, or give the reading error that stops it. -/
def format (text : String) : Except Error String :=
  (readCst text).map Cst.layout
-- #endregion format

end ButtermilkText
