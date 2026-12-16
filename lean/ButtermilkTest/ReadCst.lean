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
#guard lossless "type Celsius: int"
#guard lossless "type Celsius: int\n"
#guard lossless "  type   Celsius :int  \n\n\ttype HTTPServer: Kelvin\n\n"
#guard lossless "type Célsius: int"
#guard lossless ""
#guard lossless "\n\n"

-- The same errors as the parser.
#guard sameError "Celsius: int"
#guard sameError ": int"
#guard sameError "type : int"
#guard sameError "type"
#guard sameError "type Celsius int"
#guard sameError "type Celsius"
#guard sameError "type Celsius:"
#guard sameError "type Celsius: :"
#guard sameError "type Celsius: int\ntype Kelvin int"

-- The tree: a node for each declaration, nested as written; whitespace before a
-- node belongs to the node around it.
#guard (match readCst "type A: int\nlet a: A = 1\n" with
  | .ok (.node .file [.node .typeDecl [.token .word "type" _, .token .whitespace " " _,
      .token .word "A" _, .token .colon ":" _, .token .whitespace " " _, .token .word "int" _],
      .token .whitespace "\n" _, .node .valueDecl _, .token .whitespace "\n" _]) => true
  | _ => false)

-- Parts, and each part, are nodes.
#guard (match readCst "type P: (x: M, y: M)" with
  | .ok (.node .file [.node .typeDecl [_, _, _, _, _, .node .parts
      [.token .openParen "(" _, .node .part [.token .word "x" _, _, _, _],
       .token .comma "," _, .token .whitespace " " _, .node .part _, .token .closeParen ")" _]]]) => true
  | _ => false)

-- Choices, each choice, and a value's tag and fields are nodes.
#guard (match readCst "type S: a(x: M) | b" with
  | .ok (.node .file [.node .typeDecl [_, _, _, _, _, .node .choices
      [.node .choice [.token .word "a" _, .node .parts _], .token .whitespace " " _,
       .token .bar "|" _, .token .whitespace " " _, .node .choice [.token .word "b" _]]]]) => true
  | _ => false)
#guard (match readCst "let s: S = a(x = 1)" with
  | .ok (.node .file [.node .valueDecl [_, _, _, _, _, _, _, _, _, .node .tagValue
      [.token .word "a" _, .node .fields [_, .node .field [_, _, _, _, .token .word "1" _], _]]]]) => true
  | _ => false)

-- Lossless with the new syntax too.
#guard lossless "type Point: ( x :Meters,y: Meters )\nlet  p: Point=(x=0 , y = (a = 1))"
#guard lossless "type Shape:circle(radius: Meters)|square(side:Meters)\n\n"

end ButtermilkTest.ReadCst
