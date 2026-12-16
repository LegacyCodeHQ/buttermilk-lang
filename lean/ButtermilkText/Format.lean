import ButtermilkText.ReadCst

/-!
# Formatting

Text to its canonical layout (notebook: reference/formatting). The text is read into
a CST, and its significant tokens are written back with the layout's whitespace in
place of the whitespace that was written:

| Rule | Layout                                                                  |
| ---- | ----------------------------------------------------------------------- |
| F1   | One space after `type`                                                  |
| F2   | No space before `:`, and one space after it                             |
| F3   | One declaration per line                                                |
| F4   | The file ends with a single newline; a file with no declarations is empty |
| F5   | No space before `,` or `)` or after `(`; none between a tag and its `(`; none around `.`; one space elsewhere |
| F6   | A declaration is never broken across lines                              |
| F7   | No blank lines                                                          |

Text that cannot be read is not formatted; formatting gives its reading error.
-/

namespace ButtermilkText

open Buttermilk

-- #region format
/-- The whitespace the layout puts between two significant tokens. -/
def gap (prev next : Tok) : String :=
  if next.1 == .word && isKeyword next.2 then "\n"
  else if next.1 == .colon || next.1 == .comma || next.1 == .closeParen then ""
  else if prev.1 == .openParen || prev.1 == .dot || next.1 == .dot then ""
  else if next.1 == .openParen && prev.1 == .word then ""
  else " "

/-- Tokens after `prev`, each preceded by its gap, then the final newline. -/
def printAfter : Tok → List Tok → String
  | _, [] => "\n"
  | prev, next :: rest => gap prev next ++ next.2 ++ printAfter next rest

/-- Significant tokens in the layout. No tokens give the empty text. -/
def printToks : List Tok → String
  | [] => ""
  | t :: ts => t.2 ++ printAfter t ts

/-- A CST in the layout: its significant tokens, with the layout's whitespace. -/
def Cst.layout (tree : Cst) : String :=
  printToks ((significant tree.tokens).map fun l => (l.kind, l.text))

/-- Format a file's text, or give the reading error that stops it. -/
def format (text : String) : Except Error String :=
  (readCst text).map Cst.layout
-- #endregion format

end ButtermilkText
