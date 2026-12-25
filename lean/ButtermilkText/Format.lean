import Buttermilk.Sets
import ButtermilkText.ReadCst
import ButtermilkText.PlatformOrder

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
| F7   | One blank line where the kind of declaration changes, none within a kind but between functions and between tests; an `op` on the type just above it follows it with no blank line. A platform's members in groups (`PlatformOrder`), with a blank line between groups and before each function with a clause |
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
  /-- Remaining gaps inside a typed count's `<Type>(` prefix. -/
  countType : Nat := 0
  /-- In a platform, the kind of the member being written: `fn`, `in`, `out`,
  `in out` or `type`; empty before the first. -/
  member : String := ""
  /-- Whether that member has an `assumes` clause, and a `promises` clause. -/
  assumes : Bool := false
  promises : Bool := false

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
    (prev.1 == .word && (prev.2 == "return" || prev.2 == "returns" || prev.2 == "in"))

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

/-- Whether `next` starts a member of a platform: `fn`, `in`, `out` or `type`
directly inside it, `out type` and `type` after `in` or `out` excepted. -/
def FmtCtx.startsMember (c : FmtCtx) (prev next : Tok) : Bool :=
  c.decl == "platform" && c.depth == 1 && next.1 == .word &&
    (next.2 == "fn" || next.2 == "in" || next.2 == "out" || next.2 == "type") && !leadsKeyword prev

/-- The member of a platform that the layout is in after `next`. -/
def FmtCtx.track (c : FmtCtx) (prev next : Tok) : FmtCtx :=
  if c.decl != "platform" then { c with member := "", assumes := false, promises := false }
  else if c.startsMember prev next then { c with member := next.2, assumes := false, promises := false }
  else if c.depth == 1 && prev == (.word, "in") && next == (.word, "out") then { c with member := "in out" }
  else if c.depth == 1 && next == (.word, "assumes") then { c with assumes := true }
  else if c.depth == 1 && next == (.word, "promises") then { c with promises := true }
  else c

/-- The opening angle bracket of `count<Type>(…)`. -/
def startsCountType (prev next : Tok) : List Tok → Bool
  | (.word, _) :: (.greater, _) :: (.openParen, _) :: _ =>
    (prev == (.word, "count") || prev == (.word, removeSetItemName)) && next.1 == .less
  | _ => false

/-- The compact gaps in a typed count's prefix. -/
def countTypeGap (c : FmtCtx) (prev next : Tok) (rest : List Tok) : Bool :=
  startsCountType prev next rest ||
    (c.countType > 0 && ((prev.1 == .less && next.1 == .word) ||
      (prev.1 == .word && next.1 == .greater) || (prev.1 == .greater && next.1 == .openParen)))

/-- Where the layout is after `next`, which follows `prev`. -/
def FmtCtx.step (c : FmtCtx) (prev next : Tok) (rest : List Tok) : FmtCtx :=
  { (c.place prev next).track prev next with
    sign := next.1 == .minus && signAfter prev
    rangeRight := prev.1 == .dot && next.1 == .less
    countType := if startsCountType prev next rest then 3 else c.countType - 1 }

/-- The clauses of the platform function whose name and signature `rest` starts
with: whether it assumes, and whether it promises, up to the next member or the
platform's end. -/
def memberClauses : List Tok → Bool × Bool
  | [] => (false, false)
  | t :: rest =>
    if t.1 == .closeBrace || (t.1 == .word && (t.2 == "fn" || t.2 == "in" || t.2 == "out" || t.2 == "type")) then
      (false, false)
    else
      let (a, p) := memberClauses rest
      (a || t == (.word, "assumes"), p || t == (.word, "promises"))

/-- F7 in a platform: whether a blank line comes before the member that `next`
starts, `rest` being the tokens after it. One comes where the kind of member
changes, among `in`, `out` and `in out` types, functions with neither clause, with
`assumes` alone, with `promises` alone and with both; and before each function
with a clause, since it spans lines. Not before the first member. -/
def FmtCtx.blankBeforeMember (c : FmtCtx) (next : Tok) (rest : List Tok) : Bool :=
  let kind := if next.2 == "in" && rest.head? == some (.word, "out") then "in out" else next.2
  let (a, p) := if kind == "fn" then memberClauses rest else (false, false)
  c.member != "" && (c.member != kind || c.assumes != a || c.promises != p || a || p)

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
  /-- A blank line, then a newline and two spaces per open block. -/
  | blankIn (depth : Nat)

def Gap.text : Gap → String
  | .none => ""
  | .space => " "
  | .line depth => lineBreak depth
  | .blankLine => "\n\n"
  | .blankIn depth => "\n" ++ lineBreak depth

/-- The whitespace the layout puts between two significant tokens; `rest` are
the tokens after `next`. -/
def ordinaryGap (c : FmtCtx) (prev next : Tok) (rest : List Tok) : Gap :=
  let following := rest.head?
  if c.sign && prev.1 == .minus && next.1 == .word && isNumber next.2 then .none
  else if c.rangeRight && prev.1 == .less then .none
  else if next.1 == .equals && (prev.1 == .equals || prev.1 == .bang || prev.1 == .less || prev.1 == .greater) then .none
  -- A match arm's arrow, `=>`, is one operator.
  else if next.1 == .greater && prev.1 == .equals then .none
  else if next.1 == .closeBrace then
    if c.needs then .space else .line (c.depth - 1)
  else if next == (.word, "else") || next == (.word, "with") ||
      (next == (.word, "in") && (c.depth > 0 || c.clause) && c.decl != "platform") then .space
  else if next == (.word, "in") && c.depth == 0 && c.decl == "type" &&
      (following.any fun f => f.1 == .minus || (f.1 == .word && isNumber f.2)) then .space
  else if prev.1 == .openBrace && c.depth > 0 && !c.needs then .line c.depth
  -- A block's last value written with parts, after a step that ends a value, starts a line.
  else if c.depth > 0 && next.1 == .openParen &&
      (prev.1 == .closeParen || prev.1 == .closeBrace || prev.1 == .closeBracket || prev.1 == .text ||
        (prev.1 == .word && isNumber prev.2)) then .line c.depth
  else if next == (.word, "fn") && rest.head?.any (·.1 == .openParen) &&
      (prev.1 == .comma || prev.1 == .openParen || prev.1 == .equals) then if prev.1 == .openParen then .none else .space
  else if next.1 == .word && isKeyword next.2 && !inlineKeyword next.2 && !leadsKeyword prev then
    if c.startsMember prev next && c.blankBeforeMember next rest then .blankIn c.depth
    else if c.depth > 0 then .line c.depth else if c.blankBefore next following then .blankLine else .line 0
  -- A step or a block's last value starts a line after a step that ends a value: a
  -- name, text, `)`, `}` or `]`; `if`, `for` and `match` too, which start a value; not `and` or `or` in a condition.
  else if c.depth > 0 && !c.clause && next.1 == .word && next.2 != "returns" && next.2 != "and" && next.2 != "or" &&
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

/-- The whitespace the layout puts between two significant tokens; `rest` are
the tokens after `next`. -/
def gapKind (c : FmtCtx) (prev next : Tok) (rest : List Tok) : Gap :=
  if countTypeGap c prev next rest then .none
  else if next.1 == .word && (next.2 == "requires" || next.2 == "ensures" || next.2 == "unwraps") then .line 1
  else if next.1 == .word && (next.2 == "promises" || next.2 == "assumes") then .line (c.depth + 1)
  else if c.clause && next.1 == .openBrace then .line 0
  else if c.clause && (next.1 == .greater || next.1 == .less) then .space
  else if c.clause && (prev.1 == .greater || prev.1 == .less || prev.1 == .bang || prev.1 == .equals) then
    if next.1 == .equals then .none else .space
  else ordinaryGap c prev next rest

def gap (c : FmtCtx) (prev next : Tok) (rest : List Tok) : String :=
  (gapKind c prev next rest).text

/-- Tokens after `prev`, each preceded by its gap, then the final newline. -/
def printAfter : FmtCtx → Tok → List Tok → String
  | _, _, [] => "\n"
  | c, prev, next :: rest => gap c prev next rest ++ next.2 ++ printAfter (c.step prev next rest) next rest

/-- Where the layout is after the first token, which starts the first declaration. -/
def FmtCtx.first (t : Tok) : FmtCtx :=
  if ({} : FmtCtx).starts t then { decl := t.2 } else {}

/-- Significant tokens in the layout. No tokens give the empty text. -/
def printToks : List Tok → String
  | [] => ""
  | t :: ts => t.2 ++ printAfter (FmtCtx.first t) t ts

/-- Whether tokens grouped, `grouped`, read, and mean what `ts` meant once both
have their platforms' members in groups. -/
def sameOnceGrouped (grouped ts : List Tok) : Bool :=
  match parseToks grouped.toArray, parseToks ts.toArray with
  | .ok a, .ok b => decide (a.erase.grouped = b.erase.grouped)
  | _, _ => false

/-- The tokens the layout writes: with each platform's members in groups, when
those read, mean what the tokens meant, and group no further; otherwise as they
are. -/
def arrange (ts : List Tok) : List Tok :=
  if groupPlatforms ts != ts && groupPlatforms (groupPlatforms ts) == groupPlatforms ts &&
      sameOnceGrouped (groupPlatforms ts) ts then groupPlatforms ts
  else ts

/-- A CST in the layout: its significant tokens, arranged, with the layout's
whitespace. -/
def Cst.layout (tree : Cst) : String :=
  printToks (arrange ((significant tree.tokens).map fun l => (l.kind, l.text)))

/-- Format a file's text, or give the reading error that stops it. -/
def format (text : String) : Except Error String :=
  (readCst text).map Cst.layout
-- #endregion format

end ButtermilkText
