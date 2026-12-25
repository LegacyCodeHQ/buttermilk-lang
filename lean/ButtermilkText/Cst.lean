import ButtermilkText.Lex

/-!
# The concrete syntax tree

The CST keeps every character of the text, spaces and line breaks included, so that
the text can be written back exactly and the formatter can lay it out (notebook:
reference/formatting). It follows the data model of tree-sitter and rust-analyzer's
rowan: one generic tree of nodes and tokens, in which whitespace is a token like any
other. A file node holds a node for each declaration; a declaration holds its tokens
and a node for each part, choice and value inside it, nested as written. Whitespace
belongs to the node it is in: whitespace before a node belongs to the node around
it.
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
  /-- An operation declaration, `op Type: …`. -/
  | opDecl
  /-- An operation's parameters, `(p, q)` or `(value: any)`. -/
  | params
  /-- A name and the parts it follows, `p.x`. -/
  | path
  /-- A sum or difference, `a + b`. -/
  | binary
  /-- An operation in parentheses, `(a + b)`, or a condition's joined comparisons. -/
  | group
  /-- A negative number, `-1`: the `-` and the digits. -/
  | negative
  | decimal
  /-- A function, `entry fn main(): ExitCode needs { Console } { … }`. -/
  | fnDecl
  | precondition
  | postcondition
  /-- What a function needs, `needs { Console }`. -/
  | needs
  /-- The types a function unwraps, `unwraps Minute, SlotLength`. -/
  | unwraps
  /-- A function's body, `{ … }`. -/
  | body
  /-- A value a function declares, `let total: Meters = a + 1`. -/
  | letStep
  /-- A call, `Console.print(total)`. -/
  | callStep
  /-- `return 0`. -/
  | returnStep
  /-- A type's parts, `(x: Meters, y: Meters)`. -/
  | parts
  /-- One part of a type, `x: Meters`. -/
  | part
  /-- A type's choices, `on | off`. -/
  | choices
  /-- One choice, `circle(radius: Meters)` or `off`. -/
  | choice
  /-- A value written with a tag, `circle(radius = 5)` or `on`. -/
  | tagValue
  /-- A value's parts, `(x = 0, y = 0)`. -/
  | fields
  /-- One part of a value, `x = 0`. -/
  | field
  /-- A copy with some parts changed, `(m with day = 12)`. -/
  | copyValue
  /-- A platform's types and operations, `{ fn print(value: any): unit }`. -/
  | platformBody
  /-- An operation of a contract, `fn print(value: any): unit`. -/
  | opSig
  /-- What an operation promises, `promises current(path) == showing(outcome)`. -/
  | promise
  /-- What an operation assumes, `assumes "…"`. -/
  | assumption
  /-- One parameter of a function or a contract's operation, `value: any`. -/
  | param
  /-- A call of a function in a value, `echo(request.body)`. -/
  | call
  /-- A call of a type's function on a value, `price.withTip(50)`. -/
  | methodCall
  /-- An import, `import std.lists { count }`. -/
  | importDecl
  /-- The value a type's function belongs to, `(money: Money)` in
  `fn (money: Money) doubled()`. -/
  | receiver
  /-- A platform, `platform Console { fn print(value: any): unit }`. -/
  | platformDecl
  /-- A platform's type, `in type Request: (body: Body)`. -/
  | platformType
  /-- A test, `test hello { handle((body = "hi")) }`. -/
  | testDecl
  /-- A test's call to an entry point, `handle((body = "hi"))`. -/
  | runStep
  /-- A list type, `list<Name>` or `list<Name>+`. -/
  | rangeType
  /-- A type's range, `in 0..<60`. -/
  | limits
  | rangeValue
  | listType
  | mapType
  /-- A list, `["Ada", "Bo"]`. -/
  | listValue
  /-- A match expression, its subject, and arms. -/
  | matchValue
  | predicateType
  | typedCount
  | removalValue
  | insertionValue
  | lookupValue
  | predicateLambda
  | forValue
  | ifValue
  | comparison
  /-- A tag and the value or block it selects. -/
  | matchArm
  /-- An arm's step block ending in a value. -/
  | matchBlock
  /-- A value a call answers, `let user: User = Users.find(id)`. -/
  | askStep
  /-- A test's answer to a call, `Users.find(7) returns (id = 7, name = "Ada")`. -/
  | answerStep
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
