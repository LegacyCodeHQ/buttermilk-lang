import ButtermilkText.ReadCst

/-!
# The AST from the CST

The AST keeps what a file means. It is read from the CST's significant tokens by the
grammar, positions included, so the CST is the one source of both the text and the
positions.
-/

namespace ButtermilkText

open Buttermilk

-- #region to-ast
/-- The AST of a CST: its significant tokens read by the grammar. A CST that does not
read, which `readCst` never gives, has no declarations. -/
def Cst.toAst (tree : Cst) : File :=
  match parseTokens tree.tokens ⟨1, 1⟩ with
  | .ok file => file
  | .error _ => { decls := [] }
-- #endregion to-ast

end ButtermilkText
