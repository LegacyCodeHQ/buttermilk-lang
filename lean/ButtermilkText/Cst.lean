import ButtermilkText.Lex

/-!
# The concrete syntax tree

The CST keeps every character of the text, spaces and line breaks included, so that
the text can be written back exactly and the formatter can lay it out (notebook:
reference/formatting). It follows the data model of tree-sitter and rust-analyzer's
rowan: one generic tree of nodes and tokens, in which whitespace is a token like any
other. A file node holds a node for each declaration, and the whitespace between
them; a declaration node holds its tokens, whitespace included.
-/

namespace ButtermilkText

open Buttermilk

-- #region cst
/-- What a node is. -/
inductive NodeKind where
  /-- A whole file. -/
  | file
  /-- A type declaration, `type Name: …`. -/
  | typeDecl
  /-- A value declaration, `let name: Type = …`. -/
  | valueDecl
  deriving DecidableEq, Repr

/-- A concrete syntax tree: tokens hold the text exactly as written, and nodes group
them. -/
inductive Cst where
  /-- A token: its kind, its exact text, and where it starts. -/
  | token (kind : LexKind) (text : String) (position : Position)
  /-- A node: its kind and its children, in the order they are written. -/
  | node (kind : NodeKind) (children : List Cst)
  deriving Repr
-- #endregion cst

-- #region write
mutual
/-- A CST's tokens, in order. -/
def Cst.tokens : Cst → List Lexeme
  | .token kind text position => [⟨kind, text, position⟩]
  | .node _ children => Cst.tokensAll children

/-- The tokens of trees, one after another. -/
def Cst.tokensAll : List Cst → List Lexeme
  | [] => []
  | tree :: trees => tree.tokens ++ Cst.tokensAll trees
end

/-- A CST written back as text: every token's text, in order. -/
def Cst.write (tree : Cst) : String :=
  String.join (tree.tokens.map (·.text))
-- #endregion write

end ButtermilkText
