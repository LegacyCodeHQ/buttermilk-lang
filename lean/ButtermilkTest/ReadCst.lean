import ButtermilkText

/-!
# Reading text into a CST

Reading keeps every character (Lossless), and refuses exactly the texts `parse`
refuses, with the same errors.
-/

namespace ButtermilkTest.ReadCst

open Buttermilk ButtermilkText

/-- The text reads into a CST that writes back as the same text. -/
def lossless (text : String) : Bool :=
  match readCst text with
  | .ok cst => cst.write == text
  | .error _ => false

/-- The CST and the parser refuse the text with the same error. -/
def sameError (text : String) : Bool :=
  match readCst text, parse text with
  | .error a, .error b => a == b
  | _, _ => false

-- Lossless: every character comes back, whatever the spacing.
#guard lossless "type Celsius: u8"
#guard lossless "type Celsius: u8\n"
#guard lossless "  type   Celsius :u8  \n\n\ttype HTTPServer: Kelvin\n\n"
#guard lossless "type Célsius: u8"
#guard lossless ""
#guard lossless "\n\n"

-- The same errors as the parser.
#guard sameError "Celsius: u8"
#guard sameError ": u8"
#guard sameError "type : u8"
#guard sameError "type"
#guard sameError "type Celsius u8"
#guard sameError "type Celsius"
#guard sameError "type Celsius:"
#guard sameError "type Celsius: :"
#guard sameError "type Celsius: u8\ntype Kelvin u8"

-- The tree: whitespace inside a declaration belongs to it, and between
-- declarations to the file.
#guard (match readCst "type A: u8\n" with
  | .ok (.node .file [.node .typeDecl [_, _, .token .name "A" _, _, _, _], .token .whitespace "\n" _]) => true
  | _ => false)

end ButtermilkTest.ReadCst
