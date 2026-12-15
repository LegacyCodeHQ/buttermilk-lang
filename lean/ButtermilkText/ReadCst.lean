import ButtermilkText.Cst
import ButtermilkText.Grammar

/-!
# Reading text into a CST

Text to a concrete syntax tree that keeps every character, whitespace included
(notebook: reference/formatting). The text is lexed into runs; the grammar reads its
significant tokens, and refuses the text with the first reading error it meets; the
runs are then grouped into the tree: a node for each declaration, from its keyword
to its last token, with the whitespace between declarations in the file node.
-/

namespace ButtermilkText

open Buttermilk

-- #region build-cst
/-- The node kind a keyword starts, if the word is one. -/
def declKind? (l : Lexeme) : Option NodeKind :=
  if l.kind == .word then
    if l.text == "type" then some .typeDecl
    else if l.text == "let" then some .valueDecl
    else none
  else none

/-- The file's children so far, with the open declaration closed into a node. -/
def closeDecl : Option (NodeKind × List Cst) → List Cst → List Cst
  | some (kind, decl), file => .node kind decl.reverse :: file
  | none, file => file

/-- Group lexemes into the file's children. `file`, the open declaration and the
whitespace since the last significant token are each held newest first. -/
def group : List Lexeme → List Cst → Option (NodeKind × List Cst) → List Cst → List Cst
  | [], file, decl, ws => (ws ++ closeDecl decl file).reverse
  | l :: rest, file, decl, ws =>
    let tok := Cst.token l.kind l.text l.position
    if l.kind == .whitespace then group rest file decl (tok :: ws)
    else match declKind? l with
      | some kind => group rest (ws ++ closeDecl decl file) (some (kind, [tok])) []
      | none =>
        match decl with
        | some (kind, d) => group rest file (some (kind, tok :: ws ++ d)) []
        | none => group rest (tok :: ws ++ file) none []

/-- The CST of lexemes. -/
def buildCst (lexemes : List Lexeme) : Cst :=
  .node .file (group lexemes [] none [])
-- #endregion build-cst

-- #region read-cst
/-- Read a file's text into its CST, or the first reading error. -/
def readCst (text : String) : Except Error Cst :=
  match parseTokens (lex text).1 (lex text).2 with
  | .ok _ => .ok (buildCst (lex text).1)
  | .error e => .error e
-- #endregion read-cst

end ButtermilkText
