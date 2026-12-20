import ButtermilkText.ReadCst

/-!
# Formatting

Text to its canonical layout (notebook: reference/formatting). The text is read into
a CST, and its significant tokens are written back with the layout's whitespace in
place of the whitespace that was written:

| Rule | Layout                                                                  |
| ---- | ----------------------------------------------------------------------- |
| F1   | One space after `type`                                                  |
| F2   | No space before `:`, and one space after it                             |
| F3   | One declaration per line                                                |
| F4   | The file ends with a single newline; a file with no declarations is empty |
| F5   | No space before `,` or `)` or after `(`; none between a tag and its `(`; none around `.`; one space elsewhere |
| F6   | A declaration is never broken across lines                              |
| F7   | One blank line where the kind of declaration changes, none within a kind but between functions and between tests; an `op` on the type just above it follows it with no blank line |
| F8   | Indent each block by two spaces. Keep comparison symbols together and put `else` after the closing brace |

Text that cannot be read is not formatted; formatting gives its reading error.
-/

namespace ButtermilkText

open Buttermilk

-- #region format
/-- Where the layout is: inside a function's body, or inside its needs; and the
declaration it is in, by its keyword and the name after it (empty until written). -/
structure FmtCtx where
  depth : Nat := 0
  needs : Bool := false
  clause : Bool := false
  decl : String := ""
  name : String := ""
  /-- Whether the last token is a `-` that makes a number negative. -/
  sign : Bool := false
  /-- Whether the last token is the final character of a range operator. -/
  rangeRight : Bool := false

/-- Whether a token starts a declaration: `type`, `let`, `op`, `fn`, `entry`, `platform` or `test`
outside a body. -/
def FmtCtx.starts (c : FmtCtx) (t : Tok) : Bool :=
  c.depth == 0 && t.1 == .word &&
    (t.2 == "type" || t.2 == "let" || t.2 == "op" || t.2 == "fn" || t.2 == "entry" ||
      t.2 == "platform" || t.2 == "test" || t.2 == "import")

/-- Whether a keyword leads the keywords after it on the same line: `entry fn`,
`in out type`. -/
def leadsKeyword (t : Tok) : Bool :=
  t.1 == .word && (t.2 == "entry" || t.2 == "platform" || t.2 == "in" || t.2 == "out")

/-- Whether a `-` after `prev` makes a number negative, rather than subtracting:
it starts a value, after `=`, `(`, `,`, `+`, `-`, `return` or `in`. -/
def signAfter (prev : Tok) : Bool :=
  prev.1 == .equals || prev.1 == .openParen || prev.1 == .comma || prev.1 == .plus ||
    prev.1 == .minus || prev.1 == .slash || prev.1 == .star || prev.1 == .greater || prev.1 == .less ||
    (prev.1 == .word && (prev.2 == "return" || prev.2 == "in"))

/-- A keyword written inside a line, which starts none: `needs` and `returns` after
what they follow, `if`, `for` and `match` where a value is, and `when`, `and` and
`or` inside a guarantee. -/
def inlineKeyword (word : String) : Bool :=
  word == "needs" || word == "returns" || word == "if" || word == "for" || word == "match" ||
    word == "when" || word == "and" || word == "or"

/-- Where the layout is after `next`, apart from a sign. -/
def FmtCtx.place (c : FmtCtx) (prev next : Tok) : FmtCtx :=
  if next.1 == .word && (next.2 == "requires" || next.2 == "ensures" || next.2 == "promises" || next.2 == "assumes" ||
      next.2 == "unwraps") then
    { c with clause := true }
  else if c.clause && next.1 == .word && (next.2 == "fn" || next.2 == "in" || next.2 == "out") && c.depth > 0 then
    { c with clause := false }
  else if next.1 == .openBrace then
    if (prev.1 == .word && prev.2 == "needs") || c.decl == "import" then { c with needs := true }
    else { c with depth := c.depth + 1, clause := false }
  else if next.1 == .closeBrace then
    if c.needs then { c with needs := false } else { c with depth := c.depth - 1, clause := false }
  else if c.starts next && !leadsKeyword prev then { c with decl := next.2, name := "" }
  else if leadsKeyword prev && next.1 == .word && isKeyword next.2 then c
  else if c.name == "" && next.1 == .word then { c with name := next.2 }
  else c

/-- Where the layout is after `next`, which follows `prev`. -/
def FmtCtx.step (c : FmtCtx) (prev next : Tok) : FmtCtx :=
  { c.place prev next with
    sign := next.1 == .minus && signAfter prev
    rangeRight := prev.1 == .dot && next.1 == .less }

/-- F7: whether a blank line comes before the declaration that `next` starts, the
name after it being `following`. Not before the first, nor between declarations
of one kind, but functions, nor before an `op` on the type declared just above it. -/
def FmtCtx.blankBefore (c : FmtCtx) (next : Tok) (following : Option Tok) : Bool :=
  c.decl != "" &&
    (c.decl != next.2 || next.2 == "fn" || next.2 == "entry" || next.2 == "test" || next.2 == "platform") &&
    !(next.2 == "op" && c.decl == "type" && (following.map (·.2)) == some c.name)

/-- A newline and two spaces per open block. -/
def lineBreak (depth : Nat) : String :=
  String.ofList ('\n' :: List.replicate (2 * depth) ' ')

/-- The whitespace that can separate two tokens. -/
inductive Gap where
  | none
  | space
  | line (depth : Nat)
  | blankLine

def Gap.text : Gap → String
  | .none => ""
  | .space => " "
  | .line depth => lineBreak depth
  | .blankLine => "\n\n"

/-- The whitespace the layout puts between two significant tokens; `following` is
the token after `next`, if any. -/
def ordinaryGap (c : FmtCtx) (prev next : Tok) (following : Option Tok) : Gap :=
  if c.sign && prev.1 == .minus && next.1 == .word && isNumber next.2 then .none
  else if c.rangeRight && prev.1 == .less then .none
  else if next.1 == .equals && (prev.1 == .equals || prev.1 == .bang || prev.1 == .less || prev.1 == .greater) then .none
  -- A match arm's arrow, `=>`, is one operator.
  else if next.1 == .greater && prev.1 == .equals then .none
  else if next.1 == .closeBrace then
    if c.needs then .space else .line (c.depth - 1)
  else if next == (.word, "else") || next == (.word, "with") ||
      (next == (.word, "in") && c.depth > 0 && c.decl != "platform") then .space
  else if next == (.word, "in") && c.depth == 0 && c.decl == "type" &&
      (following.any fun f => f.1 == .minus || (f.1 == .word && isNumber f.2)) then .space
  else if prev.1 == .openBrace && c.depth > 0 && !c.needs then .line c.depth
  -- A block's last value written with parts, after a step that ends a value, starts a line.
  else if c.depth > 0 && next.1 == .openParen &&
      (prev.1 == .closeParen || prev.1 == .closeBrace || prev.1 == .closeBracket || prev.1 == .text ||
        (prev.1 == .word && isNumber prev.2)) then .line c.depth
  else if next.1 == .word && isKeyword next.2 && !inlineKeyword next.2 && !leadsKeyword prev then
    if c.depth > 0 then .line c.depth else if c.blankBefore next following then .blankLine else .line 0
  -- A step or a block's last value starts a line after a step that ends a value: a
  -- name, text, `)`, `}` or `]`; `if`, `for` and `match` too, which start a value.
  else if c.depth > 0 && !c.clause && next.1 == .word && next.2 != "returns" &&
      ((prev.1 == .word && !isKeyword prev.2) || prev.1 == .text || prev.1 == .closeParen ||
        prev.1 == .closeBrace || prev.1 == .closeBracket) then
    .line c.depth
  else if ((c.depth == 0 && c.decl == "type") || c.decl == "platform") &&
      (next.1 == .less || next.1 == .greater || prev.1 == .less || (next.1 == .plus && prev.1 == .greater)) then .none
  else if prev.1 == .openBracket || next.1 == .closeBracket then .none
  else if next.1 == .colon || next.1 == .comma || next.1 == .closeParen then .none
  else if prev.1 == .openParen || prev.1 == .dot || next.1 == .dot then .none
  else if next.1 == .openParen && prev.1 == .word && !isKeyword prev.2 then .none
  else .space

/-- The whitespace the layout puts between two significant tokens; `following` is
the token after `next`, if any. -/
def gapKind (c : FmtCtx) (prev next : Tok) (following : Option Tok) : Gap :=
  if next.1 == .word && (next.2 == "requires" || next.2 == "ensures" || next.2 == "unwraps") then .line 1
  else if next.1 == .word && (next.2 == "promises" || next.2 == "assumes") then .line (c.depth + 1)
  else if c.clause && next.1 == .openBrace then .line 0
  else if c.clause && (next.1 == .greater || next.1 == .less) then .space
  else if c.clause && (prev.1 == .greater || prev.1 == .less || prev.1 == .bang || prev.1 == .equals) then
    if next.1 == .equals then .none else .space
  else ordinaryGap c prev next following

def gap (c : FmtCtx) (prev next : Tok) (following : Option Tok) : String :=
  (gapKind c prev next following).text

/-- Tokens after `prev`, each preceded by its gap, then the final newline. -/
def printAfter : FmtCtx → Tok → List Tok → String
  | _, _, [] => "\n"
  | c, prev, next :: rest => gap c prev next rest.head? ++ next.2 ++ printAfter (c.step prev next) next rest

/-- Where the layout is after the first token, which starts the first declaration. -/
def FmtCtx.first (t : Tok) : FmtCtx :=
  if ({} : FmtCtx).starts t then { decl := t.2 } else {}

/-- Significant tokens in the layout. No tokens give the empty text. -/
def printToks : List Tok → String
  | [] => ""
  | t :: ts => t.2 ++ printAfter (FmtCtx.first t) t ts

/-- A CST in the layout: its significant tokens, with the layout's whitespace. -/
def Cst.layout (tree : Cst) : String :=
  printToks ((significant tree.tokens).map fun l => (l.kind, l.text))

/-- Format a file's text, or give the reading error that stops it. -/
def format (text : String) : Except Error String :=
  (readCst text).map Cst.layout
-- #endregion format

end ButtermilkText
