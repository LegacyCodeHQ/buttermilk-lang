import ButtermilkText

/-!
# The AST from the CST

The AST derived from the CST is the one the parser gives (SameAst), positions
included, and the same error when the text cannot be read.
-/

namespace ButtermilkTest.ToAst

open Buttermilk ButtermilkText

/-- Reading the CST and deriving its AST agrees with the parser. -/
def sameAst (text : String) : Bool :=
  match (readCst text).map Cst.toAst, parse text with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

#guard sameAst "type Celsius: u8"
#guard sameAst "type Celsius: u8\ntype HTTPServer: Kelvin\n"
#guard sameAst "  type   Celsius :u8  \n\n\ttype HTTPServer: Kelvin\n\n"
#guard sameAst "type celsius: Kelvin"
#guard sameAst "type Célsius: u8"
#guard sameAst ""
#guard sameAst "type Celsius u8"
#guard sameAst "type Celsius:"
#guard sameAst "Celsius: u8"

end ButtermilkTest.ToAst
