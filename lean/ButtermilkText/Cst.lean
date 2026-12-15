import Buttermilk.Position

/-!
# The concrete syntax tree

The CST keeps every character of the text, spaces and line breaks included, so that
the text can be written back exactly and the formatter can lay it out (notebook:
reference/formatting). It follows the data model of tree-sitter and rust-analyzer's
rowan: one generic tree of nodes and tokens, in which whitespace is a token like any
other.
-/

namespace ButtermilkText

open Buttermilk

-- #region syntax-kind
/-- What a node or token is. -/
inductive SyntaxKind where
  /-- Node: a whole file. -/
  | file
  /-- Node: one type declaration, `type Name: representation`. -/
  | typeDecl
  /-- Token: `type`. -/
  | typeKeyword
  /-- Token: a declaration's name, such as `Celsius`. -/
  | name
  /-- Token: `:`. -/
  | colon
  /-- Token: a declaration's representation, such as `u8`. -/
  | representation
  /-- Token: a run of spaces, tabs and line breaks. -/
  | whitespace
  deriving DecidableEq, Repr
-- #endregion syntax-kind

-- #region cst
/-- A concrete syntax tree: tokens hold the text exactly as written, and nodes group
them. -/
inductive Cst where
  /-- A token: its kind, its exact text, and where it starts. -/
  | token (kind : SyntaxKind) (text : String) (position : Position)
  /-- A node: its kind and its children, in the order they are written. -/
  | node (kind : SyntaxKind) (children : List Cst)
  deriving Repr
-- #endregion cst

-- #region write
mutual
/-- A CST written back as text: every token's text, in order. -/
def Cst.write : Cst → String
  | .token _ text _ => text
  | .node _ children => Cst.writeAll children

/-- Trees written back as text, one after another. -/
def Cst.writeAll : List Cst → String
  | [] => ""
  | tree :: trees => tree.write ++ Cst.writeAll trees
end
-- #endregion write

end ButtermilkText
