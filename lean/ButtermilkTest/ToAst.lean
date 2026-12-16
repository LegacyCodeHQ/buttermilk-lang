import ButtermilkText

/-!
# The AST from the CST

`parse` now reads through the CST, so it gives the AST derived from the CST by
definition. These cases were first checked against the old token parser, before it
was removed, and stay as a record of the AST the CST gives.
-/

namespace ButtermilkTest.ToAst

open Buttermilk ButtermilkText

/-- Reading the CST and deriving its AST agrees with the parser. -/
def sameAst (text : String) : Bool :=
  match (readCst text).map Cst.toAst, parse text with
  | .ok a, .ok b => toString (repr a) == toString (repr b)
  | .error a, .error b => a == b
  | _, _ => false

#guard sameAst "type Celsius: int"
#guard sameAst "type Celsius: int\ntype HTTPServer: Kelvin\n"
#guard sameAst "  type   Celsius :int  \n\n\ttype HTTPServer: Kelvin\n\n"
#guard sameAst "type celsius: Kelvin"
#guard sameAst "type Célsius: int"
#guard sameAst ""
#guard sameAst "type Celsius int"
#guard sameAst "type Celsius:"
#guard sameAst "Celsius: int"

end ButtermilkTest.ToAst
