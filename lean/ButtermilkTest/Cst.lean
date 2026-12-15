import ButtermilkText

/-!
# The concrete syntax tree

Writing a CST back joins every token's text, whitespace included, in order.
-/

namespace ButtermilkTest.Cst

open Buttermilk ButtermilkText

/-- `type Celsius:  u8` and a line break, as a CST, with its extra space kept. -/
def celsius : Cst :=
  .node .file [
    .node .typeDecl [
      .token .typeKeyword "type" ⟨1, 1⟩,
      .token .whitespace " " ⟨1, 5⟩,
      .token .name "Celsius" ⟨1, 6⟩,
      .token .colon ":" ⟨1, 13⟩,
      .token .whitespace "  " ⟨1, 14⟩,
      .token .representation "u8" ⟨1, 16⟩],
    .token .whitespace "\n" ⟨1, 18⟩]

#guard celsius.write == "type Celsius:  u8\n"

-- An empty file.
#guard (Cst.node .file []).write == ""

end ButtermilkTest.Cst
