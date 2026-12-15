import ButtermilkText.Cst
import Buttermilk.File

/-!
# The AST from the CST

The AST keeps what a file means: each declaration's name and representation, with
where each starts. All of it is read from the CST's tokens, so the CST is the one
source of both the text and the positions.
-/

namespace ButtermilkText

open Buttermilk

-- #region to-ast
/-- The text and position of the first token of this kind among the children. -/
def tokenOf (kind : SyntaxKind) (children : List Cst) : Option (String × Position) :=
  children.findSome? fun
    | .token k text position => if k == kind then some (text, position) else none
    | .node .. => none

/-- The declaration a `typeDecl` node holds. -/
def declOf : Cst → Option Decl
  | .node .typeDecl children => do
    let (name, namePosition) ← tokenOf .name children
    let (representation, representationPosition) ← tokenOf .representation children
    pure (.type { name := ⟨name, namePosition⟩,
                  body := .stored ⟨representation, representationPosition⟩ })
  | _ => none

/-- The AST of a file's CST: its declarations, in order, without the whitespace. -/
def Cst.toAst : Cst → File
  | .node .file children => { decls := children.filterMap declOf }
  | _ => { decls := [] }
-- #endregion to-ast

end ButtermilkText
