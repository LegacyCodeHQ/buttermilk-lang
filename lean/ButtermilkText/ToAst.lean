import ButtermilkText.ReadCst

/-!
# The AST from the CST

The AST keeps what a file means. It is read from the CST's significant tokens by the
grammar, positions included, so the CST is the one source of both the text and the
positions.
-/

namespace ButtermilkText

open Buttermilk

/-- Where a CST's text ends, for an error about the whole file: just after its last
word or symbol, on its last line that holds one; `1:1` for a file with none. -/
def Cst.endsAt (tree : Cst) : Position :=
  match (significant tree.tokens).getLast? with
  | some l => l.text.toList.foldl Position.after l.position
  | none => ⟨1, 1⟩

-- #region to-ast
/-- The AST of a CST: its significant tokens read by the grammar. A CST that does not
read, which `readCst` never gives, has no declarations. -/
def Cst.toAst (tree : Cst) : File :=
  match parseTokens tree.tokens tree.endsAt with
  | .ok file => file
  | .error _ => { decls := [] }
-- #endregion to-ast

end ButtermilkText
