import Buttermilk.MapLookup
import Buttermilk.Double
import ButtermilkText.Lex
import Buttermilk.File
import Buttermilk.PredicateLambda
import Buttermilk.ListRemoval
import Buttermilk.ListCount
import Buttermilk.Error

/-!
# The grammar

The significant tokens of a file, words and punctuation without whitespace, read
into its declarations (notebook: reference/types and reference/values):

```
file   = { decl }
decl   = "type" name ":" body
       | "platform" name "{" { item } "}"
       | "let" name ":" name "=" value
       | "op" name ":" opSym { "," opSym }                       -- short form
       | "op" name ":" opSym "(" name "," name ")" "=" value     -- defined form
       | [ "entry" ] "fn" name "(" [ param { "," param } ] ")" ":" name [ needs ] [ "unwraps" name { "," name } ]
         [ "requires" predicate ] [ "ensures" predicate ]
         "{" { step } "return" value "}"
       | "test" name "{" { line } "}"
line   = "let" name ":" name "=" value
       | name "(" [ value { "," value } ] ")"     -- a call to an entry point
       | name "." name "(" [ value { "," value } ] ")" "returns" value   -- an answer
item   = ( "in" [ "out" ] | "out" ) "type" name ":" body
       | opSig
opSig  = "fn" name "(" [ param { "," param } ] ")" ":" name
param  = name ":" name
body   = name                                  -- a primitive
       | "(" part { "," part } ")"             -- parts
       | choice { "|" choice }                 -- choices
       | "range" "<" name ">"                    -- half-open range
choice = name [ "(" part { "," part } ")" ]
part   = name ":" name
opSym  = "+" | "-"
value  = arithmetic [ "." "." "<" arithmetic ]
arithmetic = term { opSym term }               -- read left to right
term   = [ "-" ] number                        -- a number, negative after "-"
       | text                                  -- text: "hello"
       | name "(" field { "," field } ")"      -- a tag with parts
       | name "(" [ value { "," value } ] ")"  -- a call: echo(request.body)
       | Name "(" value ")"                    -- a conversion: Minute(minute / length * length)
       | name { "." name }                     -- a name, a tag, or a part of one
       | "(" field { "," field } ")"
       | "(" name { "." name } "with" field { "," field } ")"   -- a copy: (m with day = 12)
       | "(" arithmetic ")"                    -- one operation: (a + b) / c
       | "match" name { "." name } "{" { arm } "}"
       | "if" joined block "else" ( block | "if" … )
joined = both { "or" both }                    -- `and` binds tighter
both   = compared { "and" compared }
compared = value comparison value
         | "(" joined ")"                       -- joined by `and` or `or`
arm    = name "=>" ( value | "{" { step } value "}" )
field  = name "=" value
predicate = name comparison ( [ "-" ] number | name [ "." name ] )
comparison = "<" | "<=" | ">" | ">=" | "==" | "!="
needs  = "needs" "{" name { "," name } "}"
step   = "let" name ":" name "=" ( value | name "." name "(" [ value { "," value } ] ")" )
       | name "." name "(" [ value { "," value } ] ")"   -- a call: Console.print(a)
```

`type`, `let`, `op`, `fn`, `needs`, `return`, `entry`, `platform`, `in`, `out`,
`test`, `returns`, `requires`, `ensures` and `match` are keywords, and no name may be one.

The grammar reads tokens by their kind and text only. Each position it records is
the index of a token, which `parseTokens` then replaces with where that token
starts, so what a file means never depends on where its tokens are.
-/

namespace ButtermilkText

open Buttermilk

/-- A significant token: its kind and text. -/
abbrev Tok := LexKind × String

/-- The keywords, which no name may be. -/
def isKeyword (text : String) : Bool :=
  text == "type" || text == "let" || text == "op" || text == "fn" || text == "needs" ||
    text == "return" || text == "entry" || text == "platform" ||
    text == "in" || text == "out" || text == "test" || text == "returns" || text == "import" ||
    text == "requires" || text == "ensures" || text == "match" || text == "if" || text == "else" || text == "for" || text == "with" ||
    text == "when" || text == "and" || text == "or" || text == "promises" || text == "assumes" ||
    text == "unwraps"

/-- A token's index, recorded as a position until `parseTokens` resolves it. -/
def indexPos (i : Nat) : Position := ⟨0, i⟩

section
variable (ts : Array Tok)

/-- What is at a token index, for an error. -/
def foundAt (i : Nat) : Found :=
  match ts[i]? with
  | some (_, text) => .text text
  | none => .endOfFile

/-- An error at a token index. -/
def errorAt (id : ErrorId) (message fix : String) (i : Nat) : Error :=
  { id, message, position := indexPos i, found := foundAt ts i, fix }

/-- Whether the token at this index is of this kind. -/
def isAt (kind : LexKind) (i : Nat) : Bool :=
  match ts[i]? with
  | some (k, _) => k == kind
  | none => false

/-- A name at this index: a word that is not a keyword. -/
def nameAt (id : ErrorId) (message fix : String) (i : Nat) : Except Error (Name × Nat) :=
  match ts[i]? with
  | some (.word, text) =>
    if isKeyword text then
      .error (errorAt ts .P11 s!"`{text}` is a keyword, so it cannot be a name"
        "a name that is not a keyword: `type`, `let`, `op`, `fn`, `needs`, `return`, `entry`, `platform`, `in`, `out`, `test`, `returns`, `requires` or `ensures`" i)
    else .ok (⟨text, indexPos i⟩, i + 1)
  | _ => .error (errorAt ts id message fix i)

/-- A token of this kind at this index. -/
def expectAt (kind : LexKind) (id : ErrorId) (message fix : String) (i : Nat) :
    Except Error Nat :=
  if isAt ts kind i then .ok (i + 1) else .error (errorAt ts id message fix i)

/-- `name ":" name`. -/
def partAt (i : Nat) : Except Error (PartDecl × Nat) := do
  let (name, i) ← nameAt ts .P7 "expected a part's name" "x: Meters" i
  let i ← expectAt ts .colon .P8 s!"expected `:` after the part `{name.text}`"
    s!"{name.text}: Meters" i
  let (type, i) ← nameAt ts .P8 s!"expected the type of the part `{name.text}`"
    s!"{name.text}: Meters" i
  .ok ({ name, type }, i)

/-- The rest of `"(" part { "," part } ")"`, after `(`. `fuel` bounds the parts. -/
def partsAt : Nat → Nat → List PartDecl → Except Error (List PartDecl × Nat)
  | 0, i, _ => .error (errorAt ts .P9 "expected `)`" ")" i)
  | fuel + 1, i, acc => do
    let (part, i) ← partAt ts i
    if isAt ts .comma i then partsAt fuel (i + 1) (part :: acc)
    else
      let i ← expectAt ts .closeParen .P9 "expected `,` or `)` after a part" ", or )" i
      .ok ((part :: acc).reverse, i)

/-- One choice: a tag, alone or with its parts. -/
def choiceAt (i : Nat) : Except Error (ChoiceDecl × Nat) := do
  let (tag, i) ← nameAt ts .P10 "expected a choice" "on | off" i
  if isAt ts .openParen i then
    let (parts, i) ← partsAt ts ts.size (i + 1) []
    .ok ({ tag, parts }, i)
  else .ok ({ tag, parts := [] }, i)

/-- More choices, each after `|`. -/
def moreChoicesAt : Nat → Nat → List ChoiceDecl → Except Error (List ChoiceDecl × Nat)
  | 0, i, acc => .ok (acc.reverse, i)
  | fuel + 1, i, acc =>
    if isAt ts .bar i then do
      let (choice, i) ← choiceAt ts (i + 1)
      moreChoicesAt fuel i (choice :: acc)
    else .ok (acc.reverse, i)

/-- What a type is stored as: a primitive, parts, or choices. -/
def bodyAt (i : Nat) : Except Error (TypeBody × Nat) :=
  if isAt ts .openParen i then do
    let (parts, i) ← partsAt ts ts.size (i + 1) []
    .ok (.parts parts, i)
  else
    match ts[i]? with
    | some (.word, text) =>
      if isAt ts .openParen (i + 1) || isAt ts .bar (i + 1) then do
        let (first, j) ← choiceAt ts i
        let (rest, j) ← moreChoicesAt ts ts.size j []
        .ok (.choices (first :: rest), j)
      else if text == "predicate" && isAt ts .less (i + 1) then do
        let (item, j) ← nameAt ts .P30 "expected the item type after `predicate<`" "predicate<Item>" (i + 2)
        let j ← expectAt ts .greater .P30 "expected `>` after the predicate's item type" ">" j
        .ok (predicateBody item, j)
      else if text == "range" && isAt ts .less (i + 1) then do
        let (item, j) ← nameAt ts .P35 "expected the endpoint type after `range<`" "range<Name>" (i + 2)
        let j ← expectAt ts .greater .P35 "expected `>` after the endpoint type" ">" j
        .ok (.range item, j)
      else if (text == "list" || text == "set") && isAt ts .less (i + 1) then do
        let (item, j) ← nameAt ts .P30 "expected the items' type after `list<`" "list<Name>" (i + 2)
        let j ← expectAt ts .greater .P30 s!"expected `>` after `list<{item.text}`" s!"list<{item.text}>" j
        if isAt ts .plus j then .ok (.list item true, j + 1) else .ok (.list item false, j)
      else if isKeyword text then
        .error (errorAt ts .P4 "expected what the type is stored as after `:`" "int" i)
      else .ok (.stored ⟨text, indexPos i⟩, i + 1)
    | _ => .error (errorAt ts .P4 "expected what the type is stored as after `:`" "int" i)

/-- Whether a word is a number: one or more ASCII digits. -/
def isNumber (text : String) : Bool :=
  !text.isEmpty && text.toList.all (fun c => '0' ≤ c && c ≤ '9')

private def numericAt (i j : Nat) (digits : String) : Except Error (Value × Nat) := do
  if isAt ts .dot j then
    if let some (.word, fraction) := ts[j + 1]? then
      if isNumber fraction then
        let text := digits ++ "." ++ fraction
        if (decimalBits? text).isNone then
          throw (errorAt ts .V5 "decimal literal overflows double" "a finite binary64 value" i)
        return (.decimal text (indexPos i), j + 2)
  return (.number digits (indexPos i), j)

/-- What a text literal's body holds, its escapes read: `\"`, `\\`, `\n` and `\t`.
None when a `\` starts no escape (P24). -/
def unescape : List Char → Option (List Char)
  | [] => some []
  | '\\' :: '"' :: rest => (unescape rest).map ('"' :: ·)
  | '\\' :: '\\' :: rest => (unescape rest).map ('\\' :: ·)
  | '\\' :: 'n' :: rest => (unescape rest).map ('\n' :: ·)
  | '\\' :: 't' :: rest => (unescape rest).map ('\t' :: ·)
  | '\\' :: _ => none
  | c :: rest => (unescape rest).map (c :: ·)

/-- What a text literal holds, from its token, quotes and all. -/
def textOf? (token : String) : Option String :=
  (unescape ((token.toList.drop 1).dropLast)).map String.ofList

/-- A predicate operator and the index after its last token. -/
def comparisonAt? (i : Nat) : Option (Op × Nat) :=
  let inclusive := isAt ts .equals (i + 1)
  match ts[i]? with
  | some (.less, _) => if inclusive then some (.lessEqual, i + 2) else some (.less, i + 1)
  | some (.greater, _) => if inclusive then some (.greaterEqual, i + 2) else some (.greater, i + 1)
  | some (.equals, _) => if inclusive then some (.equal, i + 2) else none
  | some (.bang, _) => if inclusive then some (.notEqual, i + 2) else none
  | _ => none

/-- The index after the `)` that closes the parentheses open at this index, `nested`
of them inside it. -/
def afterClose : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, i, nested =>
    if isAt ts .openParen i then afterClose fuel (i + 1) (nested + 1)
    else if isAt ts .closeParen i then
      match nested with
      | 0 | 1 => some (i + 1)
      | deeper + 2 => afterClose fuel (i + 1) (deeper + 1)
    else if i < ts.size then afterClose fuel (i + 1) nested
    else none

/-- Whether parentheses that start a comparison's place are around comparisons: what
follows them neither computes with a value nor compares it. -/
def groupsCondition (i : Nat) : Bool :=
  isAt ts .openParen i &&
    match afterClose ts ts.size i 0 with
    | some j => !(isAt ts .plus j || isAt ts .minus j || isAt ts .star j || isAt ts .slash j ||
        isAt ts .dot j || (comparisonAt? ts j).isSome)
    | none => false

/-- An operation symbol in an `op` declaration. -/
def opSymAt (i : Nat) : Except Error (OpSym × Nat) :=
  match ts[i]? with
  | some (.plus, _) => .ok ({ op := .plus, position := indexPos i }, i + 1)
  | some (.minus, _) => .ok ({ op := .minus, position := indexPos i }, i + 1)
  | some (.slash, _) => .ok ({ op := .divide, position := indexPos i }, i + 1)
  | some (.star, _) => .ok ({ op := .times, position := indexPos i }, i + 1)
  | some (.word, "first") => .ok ({ op := .first, position := indexPos i }, i + 1)
  | some (.word, "append") => .ok ({ op := .append, position := indexPos i }, i + 1)
  | _ => match comparisonAt? ts i with
    | some (op, next) => .ok ({ op := op, position := indexPos i }, next)
    | none => .error (errorAt ts .P12 "expected an operation: `+`, `-`, `*`, `/`, a comparison such as `<` or `==`, `first` or `append`" "+" i)

/-- More operations, each after `,`. -/
def moreOpsAt : Nat → Nat → List OpSym → Except Error (List OpSym × Nat)
  | 0, i, acc => .ok (acc.reverse, i)
  | fuel + 1, i, acc =>
    if isAt ts .comma i then do
      let (op, i) ← opSymAt ts (i + 1)
      moreOpsAt fuel i (op :: acc)
    else .ok (acc.reverse, i)

/-- Whether a call of a type's function starts here: `.doubled(`. -/
def methodAt (i : Nat) : Bool :=
  isAt ts .dot i && isAt ts .word (i + 1) && isAt ts .openParen (i + 2)

private def rangeOpAt (i : Nat) : Bool :=
  isAt ts .dot i && isAt ts .dot (i + 1) && isAt ts .less (i + 2)

/-- The parts a name follows, each after `.`, up to a call of a type's function. -/
def pathAt : Nat → Nat → List Name → Except Error (List Name × Nat)
  | 0, i, acc => .ok (acc.reverse, i)
  | fuel + 1, i, acc =>
    if isAt ts .dot i && !methodAt ts i && !rangeOpAt ts i then do
      let (part, i) ← nameAt ts .P16 "expected a part's name after `.`" "p.x" (i + 1)
      pathAt fuel i (part :: acc)
    else .ok (acc.reverse, i)

/-- Whether `with` is at this index. -/
def withAt (i : Nat) : Bool := ts[i]? == some (.word, copyName)

/-- The name or path that a copy changes, read from `i`, when `with` follows it, and
the index of that `with`. -/
def copiedAt? (i : Nat) : Option (Name × List Name × Nat) :=
  match nameAt ts .P7 "" "" i with
  | .ok (head, j) =>
    match pathAt ts ts.size j [] with
    | .ok (path, j) => if withAt ts j then some (head, path, j) else none
    | .error _ => none
  | .error _ => none

/-- The operation at this index, if it is `+` or `-`. -/
def opAt? (i : Nat) : Option Op :=
  match ts[i]? with
  | some (.plus, _) => some .plus
  | some (.minus, _) => some .minus
  | _ => none

/-- Whether a call to an operation starts here: `Contract.operation(`. -/
def callAt (i : Nat) : Bool :=
  isAt ts .word i && isAt ts .dot (i + 1) && isAt ts .word (i + 2) && isAt ts .openParen (i + 3) &&
    match ts[i]? with
    | some (_, name) => name.front.isUpper || isKeyword name
    | none => false

/-- The name and type of a binding, followed by the start of its value. -/
def bindingAt (i : Nat) : Except Error (Name × Name × Nat) := do
  let (name, i) ← nameAt ts .P2 "expected the value's name after `let`" "let total: Meters = 0" (i + 1)
  let i ← expectAt ts .colon .P3 "expected `:` after the value's name" s!"let {name.text}: Meters = 0" i
  let (type, i) ← nameAt ts .P4 "expected the value's type after `:`" s!"let {name.text}: Meters = 0" i
  let i ← expectAt ts .equals .P5 "expected `=` after the value's type" s!"let {name.text}: {type.text} = 0" i
  .ok (name, type, i)

/-- The first arm distinguishes a removal block from a surrounding loop body. -/
private def updateBlockAt (i : Nat) (binder unchanged : String) : Bool :=
  isAt ts .openBrace i &&
    ((ts[i + 1]? == some (.word, unchanged) && isAt ts .equals (i + 2)) ||
      (ts[i + 1]? == some (.word, binder) && isAt ts .openParen (i + 2) &&
        isAt ts .closeParen (i + 4) && isAt ts .equals (i + 5)))

mutual
/-- A value: terms joined by `+` and `-`, read left to right. `depth` bounds how
deeply values nest. -/
def valueAt : Nat → Nat → Except Error (Value × Nat)
  | 0, i => .error (errorAt ts .P6 "expected a value" "25" i)
  | depth + 1, i => do
    let (first, j) ← termAt depth i
    let (first, j) ← divideAt depth ts.size first j
    let (left, j) ← chainAt depth ts.size first j
    if rangeOpAt ts j then do
      let (last, next) ← termAt depth (j + 3)
      let (last, next) ← divideAt depth ts.size last next
      let (right, next) ← chainAt depth ts.size last next
      .ok (.range left right (indexPos j), next)
    else .ok (left, j)
termination_by depth _ => (8 * depth, 0)

/-- After a value so far, each further `+ term` or `- term`. -/
def chainAt (depth : Nat) : Nat → Value → Nat → Except Error (Value × Nat)
  | 0, left, i => .ok (left, i)
  | count + 1, left, i =>
    match opAt? ts i with
    | some op => do
      let (right, j) ← termAt depth (i + 1)
      let (right, j) ← divideAt depth ts.size right j
      chainAt depth count (.binary { op, position := indexPos i } left right) j
    | none => .ok (left, i)
termination_by count _ _ => (8 * depth + 7, count)

/-- Division and multiplication group to the left, before the additive chain. -/
def divideAt (depth : Nat) : Nat → Value → Nat → Except Error (Value × Nat)
  | 0, left, i => .ok (left, i)
  | count + 1, left, i =>
    if isAt ts .slash i || isAt ts .star i then do
      let op := if isAt ts .slash i then Op.divide else Op.times
      let (right, j) ← termAt depth (i + 1)
      divideAt depth count (.binary { op, position := indexPos i } left right) j
    else .ok (left, i)
termination_by count _ _ => (8 * depth + 6, count)

/-- After `(` at `i`: a copy, one operation and `)`, or a value's parts. A name then `=`
starts parts; so does whatever starts no operand, for its error. -/
def parenAt (depth i : Nat) : Except Error (Value × Nat) :=
  let startsOperand := (isAt ts .word (i + 1) && !isAt ts .equals (i + 2)) ||
    isAt ts .minus (i + 1) || isAt ts .openParen (i + 1)
  let parts := fun (_ : Unit) => do
    let (fields, j) ← fieldsAt depth ts.size (i + 1) []
    .ok (Value.parts fields (indexPos i), j)
  if let some (head, path, w) := copiedAt? ts (i + 1) then do
    let (fields, j) ← fieldsAt depth ts.size (w + 1) []
    .ok (.method (.path head path) ⟨copyName, indexPos w⟩ [.parts fields (indexPos i)] "", j)
  else if startsOperand then do
    let (value, j) ← valueAt depth (i + 1)
    if withAt ts j then
      .error (errorAt ts .P40 "`with` copies a name, or a part of one" "name the value first, then `(m with day = 12)`" j)
    else if (comparisonAt? ts j).isSome then
      .error (errorAt ts .P40 "these parentheses hold a comparison, where a value belongs" "(a + b) / c" i)
    else match value with
    | .binary op left right =>
      if op.grouped && isAt ts .closeParen j then
        .error (errorAt ts .P40 "these parentheses group nothing" "(a + b) / c" i)
      else if op.grouped then
        .error (errorAt ts .P40 "expected an operation or `)`" ")" j)
      else do
        let j ← expectAt ts .closeParen .P40 "expected `)` after the operation in parentheses" ")" j
        .ok (.binary { op with grouped := true } left right, j)
    | _ =>
      if isAt ts .closeParen j then
        .error (errorAt ts .P40 "these parentheses group nothing" "(a + b) / c" i)
      else parts ()
  else parts ()
termination_by (8 * depth + 2, 0)

/-- One term: a number, text, a tag with parts, a call, a name and the parts it
follows, or parts. A name, `(` and a part's name with `=` is a tag with parts; a
name and `(` otherwise is a call. -/
def termAt (depth : Nat) (i : Nat) : Except Error (Value × Nat) :=
  if isAt ts .openParen i then parenAt depth i
  else if isAt ts .openBracket i then
    if isAt ts .closeBracket (i + 1) then .ok (.list [] (indexPos i), i + 2)
    else do
      let (items, j) ← itemsAt depth ts.size (i + 1) []
      .ok (.list items (indexPos i), j)
  else
    match ts[i]? with
    | some (.minus, _) =>
      match ts[i + 1]? with
      | some (.word, text) =>
        if isNumber text then numericAt ts i (i + 2) ("-" ++ text)
        else .error (errorAt ts .P6 "expected a number after `-`" "-1" (i + 1))
      | _ => .error (errorAt ts .P6 "expected a number after `-`" "-1" (i + 1))
    | some (.word, "if") => conditionalAt depth i
    | some (.word, "fn") => predicateLambdaAt depth i
    | some (.word, "for") => forAt depth i
    | some (.word, "match") => do
      let (subject, j) ← nameAt ts .P34 "expected a name after `match`" "match value { … }" (i + 1)
      if isAt ts .openParen j then
        let (args, j) ← if isAt ts .closeParen (j + 1) then .ok ([], j + 2)
          else callArgsAt depth ts.size (j + 1) []
        let j ← expectAt ts .openBrace .P34 "expected `{` after the matched call" "{" j
        let (arms, j) ← matchArmsAt depth ts.size j []
        .ok (.matchCall subject args arms (indexPos i), j)
      else
        let (parts, j) ← pathAt ts ts.size j []
        let j ← expectAt ts .openBrace .P34 "expected `{` after the matched name" "{" j
        let (arms, j) ← matchArmsAt depth ts.size j []
        .ok (.matchValue subject parts arms (indexPos i), j)
    | some (.word, text) =>
      if isKeyword text then .error (errorAt ts .P6 "expected a value" "25" i)
      else if isNumber text then numericAt ts i (i + 1) text
      else if text == removeSetItemName && isAt ts .less (i + 1) &&
          isAt ts .greater (i + 3) && isAt ts .openParen (i + 4) then do
        let (remainingType, afterType) ← nameAt ts .P6 "expected a declared remainder set type" "EligibleDriverIds" (i + 2)
        let (arguments, j) ← callArgsAt depth ts.size (afterType + 2) []
        let j ← expectAt ts .openBrace .P34 "expected removal outcomes" "{" j
        let call := Value.call ⟨text, indexPos i⟩ (.path remainingType [] :: arguments)
        removalArmsAt depth call (indexPos i) j
      else if text == countName && isAt ts .less (i + 1) &&
          isAt ts .greater (i + 3) && isAt ts .openParen (i + 4) then do
        let (resultType, j) ← nameAt ts .P6 "expected a declared count result type" "DownloadCount" (i + 2)
        let (argument, j) ← valueAt depth (j + 2)
        let j ← expectAt ts .closeParen .P6 "expected `)` after the list to count" ")" j
        methodsAt depth ts.size (typedCount resultType argument (indexPos i)) j
      else if isAt ts .openParen (i + 1) && text.front.isUpper &&
          !(isAt ts .word (i + 2) && isAt ts .equals (i + 3)) && !isAt ts .closeParen (i + 2) then do
        -- A type's name and one value in parentheses is a conversion, `Minute(…)`.
        -- Otherwise it reads as before: a word then `=` after `(` is a tag with
        -- parts, and no value or several a call, which the checker refuses.
        let (arguments, j) ← callArgsAt depth ts.size (i + 2) []
        match arguments with
        | [value] => methodsAt depth ts.size (.convert ⟨text, indexPos i⟩ value) j
        | _ => methodsAt depth ts.size (.call ⟨text, indexPos i⟩ arguments) j
      else if isAt ts .openParen (i + 1) then
        if isAt ts .word (i + 2) && isAt ts .equals (i + 3) then do
          let (fields, j) ← fieldsAt depth ts.size (i + 2) []
          .ok (.tag ⟨text, indexPos i⟩ fields, j)
        else if isAt ts .closeParen (i + 2) then methodsAt depth ts.size (.call ⟨text, indexPos i⟩ []) (i + 3)
        else do
          let (arguments, j) ← callArgsAt depth ts.size (i + 2) []
          let call := Value.call ⟨text, indexPos i⟩ arguments
          if isRemovalName text && updateBlockAt ts j "matched" "noMatch" then
            removalArmsAt depth call (indexPos i) (j + 1)
          else if text == addSetItemName && updateBlockAt ts j "inserted" "alreadyPresent" then
            removalArmsAt depth call (indexPos i) (j + 1) insertionMarker
          else if text == getMapItemName && updateBlockAt ts j "matched" "noMatch" then
            removalArmsAt depth call (indexPos i) (j + 1) mapLookupMarker
          else methodsAt depth ts.size call j
      else do
        let (parts, j) ← pathAt ts ts.size (i + 1) []
        methodsAt depth ts.size (.path ⟨text, indexPos i⟩ parts) j
    | some (.text, token) =>
      match textOf? token with
      | some s => .ok (.text s (indexPos i), i + 1)
      | none => .error (errorAt ts .P24 "a `\\` that starts no escape in text"
          "an escape: `\\\"`, `\\\\`, `\\n` or `\\t`" i)
    | _ => .error (errorAt ts .P6 "expected a value" "25" i)
termination_by (8 * depth + 6, 0)

/-- The named item, iterable, initial state and body of a fold. -/
def forAt : Nat → Nat → Except Error (Value × Nat)
  | 0, i => .error (errorAt ts .P36 "expected a for expression" "for item in items with state = initial { state }" i)
  | depth + 1, i => do
    let (item, j) ← nameAt ts .P36 "expected an item name after `for`" "for item in items" (i + 1)
    if ts[j]? != some (.word, "in") then
      throw (errorAt ts .P36 "expected `in` after the item name" "in items" j)
    let (collection, j) ← valueAt depth (j + 1)
    if ts[j]? != some (.word, "with") then
      throw (errorAt ts .P36 "expected `with` after the collection" "with state = initial" j)
    let (acc, j) ← nameAt ts .P36 "expected an accumulator name after `with`" "with state = initial" (j + 1)
    let j ← expectAt ts .equals .P36 "expected `=` after the accumulator name" "=" j
    let (initial, j) ← valueAt depth j
    let j ← expectAt ts .openBrace .P36 "expected `{` before the body" "{" j
    let (steps, result, next) ← armBlockAt depth ts.size j []
    pure (.forValue item collection "" acc initial ⟨some steps, result⟩ (indexPos i), next)
termination_by depth _ => (8 * depth + 5, 0)

/-- One comparison of a condition, or joined comparisons in parentheses. -/
def ifComparisonAt : Nat → Nat → Except Error (IfCondition × Nat)
  | 0, i => .error (errorAt ts .P6 "expected a value" "25" i)
  | depth + 1, i =>
    if groupsCondition ts i then do
      let (inner, j) ← ifDisjunctionAt depth ts.size (i + 1)
      match inner with
      | .compare .. | .group .. =>
        .error (errorAt ts .P40 "these parentheses group nothing" "(a < b or b < c) and c < d" i)
      | _ => do
        let j ← expectAt ts .closeParen .P40 "expected `)` after the comparisons in parentheses" ")" j
        .ok (.group inner (indexPos i), j)
    else do
      let (left, j) ← valueAt (depth + 1) i
      let some (op, afterOp) := comparisonAt? ts j
        | match left with
          | .call _ [_] => .ok (predicateCondition left, j)
          | _ => .error (errorAt ts .P34 "expected a comparison operator in the condition" "==" j)
      let (right, next) ← valueAt (depth + 1) afterOp
      .ok (.compare { op, position := indexPos j } left right, next)
termination_by depth _ => (8 * depth + 1, 0)

/-- Comparisons joined by `and`. -/
def ifConjunctionAt (depth : Nat) : Nat → Nat → Except Error (IfCondition × Nat)
  | 0, i => ifComparisonAt depth i
  | count + 1, i => do
    let (left, j) ← ifComparisonAt depth i
    if ts[j]? == some (.word, "and") then do
      let (right, next) ← ifConjunctionAt depth count (j + 1)
      .ok (.both left right (indexPos j), next)
    else .ok (left, j)
termination_by count _ => (8 * depth + 2, count)

/-- Conjunctions joined by `or`: `and` binds tighter. -/
def ifDisjunctionAt (depth : Nat) : Nat → Nat → Except Error (IfCondition × Nat)
  | 0, i => ifConjunctionAt depth ts.size i
  | count + 1, i => do
    let (left, j) ← ifConjunctionAt depth ts.size i
    if ts[j]? == some (.word, "or") then do
      let (right, next) ← ifDisjunctionAt depth count (j + 1)
      .ok (.either left right (indexPos j), next)
    else .ok (left, j)
termination_by count _ => (8 * depth + 3, count)

/-- An inline predicate, consisting of one typed parameter and a condition. -/
def predicateLambdaAt : Nat → Nat → Except Error (Value × Nat)
  | 0, i => .error (errorAt ts .P6 "expected a predicate lambda" "fn (item: Item) { item == selected }" i)
  | depth + 1, i => do
    let j ← expectAt ts .openParen .P6 "expected `(` after `fn`" "(" (i + 1)
    let (param, j) ← partAt ts j
    let j ← expectAt ts .closeParen .P6 "expected `)` after the predicate parameter" ")" j
    let j ← expectAt ts .openBrace .P6 "expected `{` before the predicate condition" "{" j
    let (condition, j) ← ifDisjunctionAt depth ts.size j
    let j ← expectAt ts .closeBrace .P6 "expected `}` after the predicate condition" "}" j
    let lambda := predicateLambda param.name param.type condition (indexPos i)
    if !lambda.platformFree then
      throw (errorAt ts .P6 "a predicate cannot call a platform" "read a value already in scope" i)
    return (lambda, j)
termination_by depth _ => (8 * depth + 5, 0)

/-- A condition followed by a braced branch and its mandatory alternative. -/
def conditionalAt : Nat → Nat → Except Error (Value × Nat)
  | 0, i => .error (errorAt ts .P34 "expected a conditional branch" "if left == right { value } else { value }" i)
  | depth + 1, i => do
    let (condition, j) ← ifDisjunctionAt depth ts.size (i + 1)
    let j' ← expectAt ts .openBrace .P34 "expected `{` after the condition" "{" j
    let (yesSteps, yesValue, k) ← armBlockAt depth ts.size j' []
    if ts[k]? != some (.word, "else") then
      .error (errorAt ts .P34 "expected `else` after the first branch" "else { value }" k)
    else if ts[k + 1]? == some (.word, "if") then do
      let (noValue, next) ← conditionalAt depth (k + 1)
      .ok (condition.choose ⟨some yesSteps, yesValue⟩ ⟨none, noValue⟩ (indexPos i), next)
    else do
      let k ← expectAt ts .openBrace .P34 "expected `{` or `if` after `else`" "else { value }" (k + 1)
      let (noSteps, noValue, next) ← armBlockAt depth ts.size k []
      .ok (condition.choose ⟨some yesSteps, yesValue⟩ ⟨some noSteps, noValue⟩ (indexPos i), next)
termination_by depth _ => (8 * depth + 5, 0)

/-- Both collection update outcomes, with a binding in the changed arm. -/
def removalArmsAt (depth : Nat) (call : Value) (position : Position) (i : Nat)
    (marker : String := removalMarker) : Except Error (Value × Nat) := do
  let inserting := marker == insertionMarker
  let bound := if inserting then "inserted" else "matched"
  let unbound := if inserting then "alreadyPresent" else "noMatch"
  let (first, firstBody, j) ← removalArmAt depth i bound unbound
  let (second, secondBody, j) ← removalArmAt depth j bound unbound
  let j ← expectAt ts .closeBrace .P34 "expected `}` after the update outcomes" "}" j
  match first, second with
  | some remaining, none =>
    return (.ifValue ⟨.greater, position, true⟩ call (.path remaining [])
      marker firstBody secondBody position, j)
  | none, some remaining =>
    return (.ifValue ⟨.greater, position, false⟩ call (.path remaining [])
      marker secondBody firstBody position, j)
  | _, _ => throw (errorAt ts .P34 s!"expected one `{unbound}` arm and one `{bound}` arm"
      s!"{unbound} => … {bound}(items) => …" i)
termination_by (8 * depth + 5, 1)

def removalArmAt (depth i : Nat) (bound unbound : String) :
    Except Error (Option Name × ConditionalBranch Value × Nat) := do
  let (binder, j) ←
    if ts[i]? == some (.word, unbound) then pure (none, i + 1)
    else if ts[i]? == some (.word, bound) then do
      let j ← expectAt ts .openParen .P34 s!"expected `(` after `{bound}`" "(" (i + 1)
      let (name, j) ← nameAt ts .P34 "expected a name for the updated collection" "items" j
      let j ← expectAt ts .closeParen .P34 "expected `)` after the collection name" ")" j
      pure (some name, j)
    else throw (errorAt ts .P34 "expected an update outcome" s!"{unbound} or {bound}(items)" i)
  let j ← expectAt ts .equals .P34 "expected `=>` after the update outcome" "=>" j
  let j ← expectAt ts .greater .P34 "expected `=>` after the update outcome" "=>" j
  if isAt ts .openBrace j then
    let (steps, result, next) ← armBlockAt depth ts.size (j + 1) []
    return (binder, ⟨some steps, result⟩, next)
  else
    let (result, next) ← valueAt depth j
    return (binder, ⟨none, result⟩, next)
termination_by (8 * depth + 5, 0)

/-- The arms of a match, followed by its closing brace. -/
def matchArmsAt (depth : Nat) : Nat → Nat → List (MatchArm Value) →
    Except Error (List (MatchArm Value) × Nat)
  | 0, i, _ => .error (errorAt ts .P34 "expected `}` after the match arms" "}" i)
  | count + 1, i, arms =>
    if isAt ts .closeBrace i then .ok (arms.reverse, i + 1)
    else do
      let (armTag, j) ← nameAt ts .P34 "expected a choice tag or `}`" "tag => value" i
      let j ← expectAt ts .equals .P34 "expected `=>` after the choice tag" "=>" j
      let j ← expectAt ts .greater .P34 "expected `=>` after the choice tag" "=>" j
      if isAt ts .openBrace j then do
        let (steps, result, next) ← armBlockAt depth ts.size (j + 1) []
        matchArmsAt depth count next (⟨armTag, some steps, result⟩ :: arms)
      else do
        let (result, next) ← valueAt depth j
        matchArmsAt depth count next (⟨armTag, none, result⟩ :: arms)
termination_by count _ _ => (8 * depth + 5, count)

/-- The steps and final value of an arm block. -/
def armBlockAt (depth : Nat) : Nat → Nat → List Step → Except Error (List Step × Value × Nat)
  | 0, i, _ => .error (errorAt ts .P34 "expected a value and `}` at the end of the arm" "value }" i)
  | count + 1, i, steps => do
    if ts[i]? == some (.word, "let") then do
      let (name, type, j) ← bindingAt ts i
      if callAt ts j then do
        let (platform, operation, arguments, next) ← armCallAt depth j
        armBlockAt depth count next (.ask name type platform operation arguments :: steps)
      else do
        let (value, next) ← valueAt depth j
        armBlockAt depth count next (.bind name type value :: steps)
    else if callAt ts i then do
      let (platform, operation, arguments, next) ← armCallAt depth i
      armBlockAt depth count next (.call platform operation arguments :: steps)
    else
      let (result, j) ← valueAt depth i
      let j ← expectAt ts .closeBrace .P34 "expected `}` after the arm's value" "}" j
      .ok (steps.reverse, result, j)
termination_by count _ _ => (8 * depth + 4, count)

/-- A platform call inside an arm block. -/
def armCallAt (depth i : Nat) : Except Error (Name × Name × List Value × Nat) := do
  let (platform, _) ← nameAt ts .P20 "expected a platform's name" "Users.find(id)" i
  let (operation, _) ← nameAt ts .P21 "expected an operation after `.`" s!"{platform.text}.find(id)" (i + 2)
  let (arguments, next) ←
    if isAt ts .closeParen (i + 4) then .ok ([], i + 5)
    else callArgsAt depth ts.size (i + 4) []
  .ok (platform, operation, arguments, next)
termination_by (8 * depth + 3, 0)

/-- After a value a type's function can be called on, each call of one:
`.doubled()`, `.withTip(50)`. -/
def methodsAt (depth : Nat) : Nat → Value → Nat → Except Error (Value × Nat)
  | 0, target, i => .ok (target, i)
  | count + 1, target, i =>
    if methodAt ts i then
      match ts[i + 1]? with
      | some (_, name) => do
        let fn : Name := ⟨name, indexPos (i + 1)⟩
        if isKeyword name then
          .error (errorAt ts .P11 s!"`{name}` is a keyword, so it cannot be a name" "doubled" (i + 1))
        else if isAt ts .closeParen (i + 3) then
          methodsAt depth count (.method target fn [] "") (i + 4)
        else do
          let (arguments, j) ← callArgsAt depth ts.size (i + 3) []
          methodsAt depth count (.method target fn arguments "") j
      | none => .ok (target, i)
    else .ok (target, i)
termination_by count _ _ => (8 * depth + 2, count)

/-- The rest of `"(" field { "," field } ")"`, after `(`. -/
def fieldsAt (depth : Nat) : Nat → Nat → List (Name × Value) → Except Error (List (Name × Value) × Nat)
  | 0, i, _ => .error (errorAt ts .P9 "expected `)`" ")" i)
  | count + 1, i, acc => do
    let (name, i) ← nameAt ts .P7 "expected a part's name" "x = 0" i
    let i ← expectAt ts .equals .P8 s!"expected `=` after the part `{name.text}`"
      s!"{name.text} = 0" i
    let (value, i) ← valueAt depth i
    if isAt ts .comma i then fieldsAt depth count (i + 1) ((name, value) :: acc)
    else
      let i ← expectAt ts .closeParen .P9 "expected `,` or `)` after a part" ", or )" i
      .ok (((name, value) :: acc).reverse, i)
termination_by count _ _ => (8 * depth + 1, count)

/-- The rest of a list, after `[`: each item after `,`, then `]`. -/
def itemsAt (depth : Nat) : Nat → Nat → List Value → Except Error (List Value × Nat)
  | 0, i, _ => .error (errorAt ts .P29 "expected `]`" "]" i)
  | count + 1, i, acc => do
    let (value, i) ← valueAt depth i
    if isAt ts .comma i then itemsAt depth count (i + 1) (value :: acc)
    else
      let i ← expectAt ts .closeBracket .P29 "expected `,` or `]` after an item" ", or ]" i
      .ok ((value :: acc).reverse, i)
termination_by count _ _ => (8 * depth + 1, count)

/-- The rest of a call's values, after `(`: each after `,`, then `)`. -/
def callArgsAt (depth : Nat) : Nat → Nat → List Value → Except Error (List Value × Nat)
  | 0, i, _ => .error (errorAt ts .P27 "expected `)`" ")" i)
  | count + 1, i, acc => do
    let (value, i) ← valueAt depth i
    if isAt ts .comma i then callArgsAt depth count (i + 1) (value :: acc)
    else
      let i ← expectAt ts .closeParen .P27 "expected `,` or `)` after a value in a call" ", or )" i
      .ok ((value :: acc).reverse, i)
termination_by count _ _ => (8 * depth + 1, count)
end

/-- More needs, each after `,`, then `}`. -/
def needsAt : Nat → Nat → List Name → Except Error (List Name × Nat)
  | 0, i, _ => .error (errorAt ts .P18 "expected `}` after the needs" "needs { Console }" i)
  | fuel + 1, i, acc => do
    let (need, i) ← nameAt ts .P18 "expected a contract in `needs`" "needs { Console }" i
    if isAt ts .comma i then needsAt fuel (i + 1) (need :: acc)
    else
      let i ← expectAt ts .closeBrace .P18 "expected `,` or `}` after a need" "needs { Console }" i
      .ok ((need :: acc).reverse, i)

/-- The types a function unwraps, after `unwraps`, each after `,`. `fuel` bounds
them (notebook: reference/conversions). -/
def unwrapsAt : Nat → Nat → List Name → Except Error (List Name × Nat)
  | 0, i, _ => .error (errorAt ts .P2 "expected a type after `unwraps`" "unwraps Minute" i)
  | fuel + 1, i, acc => do
    let (type, i) ← nameAt ts .P2 "expected a type after `unwraps`" "unwraps Minute, SlotLength" i
    if isAt ts .comma i then unwrapsAt fuel (i + 1) (type :: acc) else .ok ((type :: acc).reverse, i)

/-- A call's values, each after `,`, then `)`. `fuel` bounds them. -/
def argsAt (fix : String) : Nat → Nat → List Value → Except Error (List Value × Nat)
  | 0, i, _ => .error (errorAt ts .P21 "expected `)` after the call's values" fix i)
  | fuel + 1, i, acc => do
    let (value, i) ← valueAt ts ts.size i
    if isAt ts .comma i then argsAt fix fuel (i + 1) (value :: acc)
    else
      let i ← expectAt ts .closeParen .P21 "expected `,` or `)` after a value in a call" fix i
      .ok ((value :: acc).reverse, i)

/-- A call to an operation, from its contract's name: `Contract.operation(values)`. -/
def opCallAt (i : Nat) : Except Error (Name × Name × List Value × Nat) := do
  let (contract, _) ← nameAt ts .P20 "expected a platform's name" "Users.find(id)" i
  let (operation, _) ← nameAt ts .P21 "expected an operation after `.`" s!"{contract.text}.find(id)" (i + 2)
  let (arguments, i) ←
    if isAt ts .closeParen (i + 4) then .ok ([], i + 5)
    else argsAt ts s!"{contract.text}.{operation.text}(a)" ts.size (i + 4) []
  .ok (contract, operation, arguments, i)

/-- A value a function declares: `let name: Type = value`, from `let`; or the answer
of a call, `let user: User = Users.find(id)`. -/
def letStepAt (i : Nat) : Except Error (Step × Nat) := do
  let (name, type, i) ← bindingAt ts i
  if callAt ts i then do
    let (contract, operation, arguments, i) ← opCallAt ts i
    .ok (.ask name type contract operation arguments, i)
  else do
    let (value, i) ← valueAt ts ts.size i
    .ok (.bind name type value, i)

/-- A call: `Contract.operation(values)`. -/
def callStepAt (i : Nat) : Except Error (Step × Nat) := do
  let (contract, i) ← nameAt ts .P20 "expected a step: `let`, a call such as `Console.print(a)`, or `return`"
    "Console.print(a)" i
  let i ← expectAt ts .dot .P21 s!"expected `.` after `{contract.text}`" s!"{contract.text}.print(a)" i
  let (operation, i) ← nameAt ts .P21 "expected an operation after `.`" s!"{contract.text}.print(a)" i
  let fix := s!"{contract.text}.{operation.text}(a)"
  let i ← expectAt ts .openParen .P21 s!"expected `(` after `{operation.text}`" fix i
  let (arguments, i) ←
    if isAt ts .closeParen i then .ok ([], i + 1) else argsAt ts fix ts.size i []
  .ok (.call contract operation arguments, i)

/-- An operation's parameters, each after `,`, then `)`. `fuel` bounds them. -/
def paramsAt (op : Name) : Nat → Nat → List ParamDecl → Except Error (List ParamDecl × Nat)
  | 0, i, _ => .error (errorAt ts .P14 "expected `)` after the parameters" s!"fn {op.text}(value: any)" i)
  | fuel + 1, i, acc => do
    let (name, i) ← nameAt ts .P13 "expected a parameter's name" s!"fn {op.text}(value: any)" i
    let i ← expectAt ts .colon .P3 s!"expected `:` after the parameter `{name.text}`"
      s!"{name.text}: any" i
    let (type, i) ← nameAt ts .P4 s!"expected the type of the parameter `{name.text}`"
      s!"{name.text}: any" i
    if isAt ts .comma i then paramsAt op fuel (i + 1) ({ name, type } :: acc)
    else
      let i ← expectAt ts .closeParen .P14 "expected `,` or `)` after a parameter"
        s!"fn {op.text}({name.text}: {type.text})" i
      .ok (({ name, type } :: acc).reverse, i)

/-- Two expressions compared: `result <= minute`. -/
private def comparisonAt (i : Nat) : Except Error (Condition × Nat) := do
  let fix := "ensures result <= minute"
  let (left, j) ← valueAt ts ts.size i
  let inclusive := isAt ts .equals (j + 1)
  let comparison ←
    if isAt ts .greater j then pure (if inclusive then Comparison.ge else .gt)
    else if isAt ts .less j then pure (if inclusive then Comparison.le else .lt)
    else if inclusive && isAt ts .equals j then pure Comparison.eq
    else if inclusive && isAt ts .bang j then pure Comparison.ne
    else throw (errorAt ts .P31 "expected a comparison between two expressions" fix j)
  let (right, k) ← valueAt ts ts.size (j + if inclusive then 2 else 1)
  return (.compare left comparison right, k)

/-- Comparisons joined by `and`. -/
private def conjunctionAt : Nat → Nat → Except Error (Condition × Nat)
  | 0, i => comparisonAt ts i
  | fuel + 1, i => do
    let (c, j) ← comparisonAt ts i
    if ts[j]? == some (.word, "and") then
      let (rest, k) ← conjunctionAt fuel (j + 1)
      return (.both c rest, k)
    else return (c, j)

/-- Conjunctions joined by `or`: `and` binds tighter. -/
private def disjunctionAt : Nat → Nat → Except Error (Condition × Nat)
  | 0, i => conjunctionAt ts ts.size i
  | fuel + 1, i => do
    let (c, j) ← conjunctionAt ts ts.size i
    if ts[j]? == some (.word, "or") then
      let (rest, k) ← disjunctionAt fuel (j + 1)
      return (.either c rest, k)
    else return (c, j)

/-- What an operation promises, each after `promises`. -/
private def promisesAt : Nat → Nat → Except Error (List Promise × Nat)
  | 0, i => pure ([], i)
  | fuel + 1, i =>
    if ts[i]? == some (.word, "promises") then do
      let (holds, j) ← disjunctionAt ts ts.size (i + 1)
      let (rest, k) ← promisesAt fuel j
      return ({ holds, keyword := indexPos i } :: rest, k)
    else pure ([], i)

/-- What an operation assumes, each after `assumes`, in quotes. -/
private def assumesAt : Nat → Nat → Except Error (List Assumption × Nat)
  | 0, i => pure ([], i)
  | fuel + 1, i =>
    if ts[i]? == some (.word, "assumes") then
      match ts[i + 1]? with
      | some (.text, token) =>
        match textOf? token with
        | some text => do
          let (rest, k) ← assumesAt fuel (i + 2)
          return ({ text, keyword := indexPos i } :: rest, k)
        | none => throw (errorAt ts .P24 "a `\\` that starts no escape in text"
            "an escape: `\\\"`, `\\\\`, `\\n` or `\\t`" (i + 1))
      | _ => throw (errorAt ts .P37 "expected what the operation assumes, in quotes, after `assumes`"
          "assumes \"the system replaces a notification with the same identifier\"" (i + 1))
    else pure ([], i)

/-- An operation of a contract: `fn name(params): Type`, from `fn`. -/
def contractOpAt (i : Nat) : Except Error (ContractOpDecl × Nat) := do
  let (name, i) ← nameAt ts .P2 "expected the operation's name after `fn`"
    "fn print(value: any): unit" (i + 1)
  let i ← expectAt ts .openParen .P17 s!"expected `(` after `{name.text}`"
    s!"fn {name.text}(value: any): unit" i
  let (params, i) ←
    if isAt ts .closeParen i then .ok ([], i + 1) else paramsAt ts name ts.size i []
  let i ← expectAt ts .colon .P3 "expected `:` after the parameters" s!"fn {name.text}(…): unit" i
  let (result, i) ← nameAt ts .P4 "expected what the operation returns after `:`"
    s!"fn {name.text}(…): unit" i
  let (promises, i) ← promisesAt ts ts.size i
  let (assumes, i) ← assumesAt ts ts.size i
  if ts[i]? == some (.word, "promises") then
    throw (errorAt ts .P37 "write every `promises` before the `assumes` clauses"
      "promises current(path) == showing(outcome) assumes \"…\"" i)
  .ok ({ name, params, result, promises, assumes }, i)

/-- A function's steps, up to `return`, its value and `}`. -/
def stepsAt : Nat → Nat → List Step → Except Error (List Step × Value × Nat)
  | 0, i, _ => .error (errorAt ts .P20 "expected `return`" "return 0" i)
  | fuel + 1, i, acc =>
    match ts[i]? with
    | some (.word, "return") => do
      let (value, i) ← valueAt ts ts.size (i + 1)
      let i ← expectAt ts .closeBrace .P22 "expected `}` after `return` and its value" "}" i
      .ok (acc.reverse, value, i)
    | some (.word, "let") => do
      let (step, i) ← letStepAt ts i
      stepsAt fuel i (step :: acc)
    | _ => do
      let (step, i) ← callStepAt ts i
      stepsAt fuel i (step :: acc)

/-- A test's lines, up to `}`: `let`s and calls. `fuel` bounds them. -/
def testLinesAt : Nat → Nat → List TestLine → Except Error (List TestLine × Nat)
  | 0, i, _ => .error (errorAt ts .P28 "expected `}` to end the test" "}" i)
  | fuel + 1, i, acc =>
    match ts[i]? with
    | some (.closeBrace, _) => .ok (acc.reverse, i + 1)
    | some (.word, "let") => do
      let (step, i) ← letStepAt ts i
      match step with
      | .bind name type value => testLinesAt fuel i (.bind name type value :: acc)
      | .ask _ _ contract _ _ => .error (errorAt ts .P28
          "a test calls no operation: it gives the call's answer" "Users.find(7) returns …"
          contract.position.column)
      | .call .. => testLinesAt fuel i acc
    | some (.word, w) =>
      if callAt ts i then do
        let (contract, operation, arguments, j) ← opCallAt ts i
        if ts[j]? == some (.word, "returns") then do
          let (value, j) ← valueAt ts ts.size (j + 1)
          testLinesAt fuel j (.answer contract operation arguments value :: acc)
        else .error (errorAt ts .P28 "expected `returns` and the call's answer"
          s!"{contract.text}.{operation.text}(…) returns …" j)
      else if !isKeyword w && isAt ts .openParen (i + 1) then do
        let (args, j) ←
          if isAt ts .closeParen (i + 2) then .ok ([], i + 3)
          else argsAt ts s!"{w}(…)" ts.size (i + 2) []
        testLinesAt fuel j (.run ⟨w, indexPos i⟩ args :: acc)
      else .error (errorAt ts .P28 "expected `let` or a call to an entry point in the test"
        "handle(…)" i)
    | _ => .error (errorAt ts .P28 "expected `let` or a call to an entry point in the test"
        "handle(…)" i)

/-- A test, from `test`: `test name { lines }`. -/
def testAt (i : Nat) : Except Error (Decl × Nat) := do
  let (name, i) ← nameAt ts .P2 "expected the test's name after `test`" "test hello { handle(…) }" (i + 1)
  let i ← expectAt ts .openBrace .P19 "expected `{` to start the test's body"
    s!"test {name.text} \{ handle(…) }" i
  let (lines, i) ← testLinesAt ts ts.size i []
  .ok (.test { name, lines }, i)

/-- A type, from `type`: `type Name: body`. -/
def typeDeclAt (i : Nat) : Except Error (TypeDecl × Nat) := do
  let (name, i) ← nameAt ts .P2 "expected the type's name after `type`" "type Celsius: int" (i + 1)
  let i ← expectAt ts .colon .P3 "expected `:` after the type's name"
    s!"type {name.text}: {match ts[i]? with | some (.word, w) => w | _ => "int"}" i
  if ts[i]? == some (.word, "map") && isAt ts .less (i + 1) then
    let (key, j) ← nameAt ts .P30 "expected the key type after `map<`" "map<Key, Value>" (i + 2)
    let j ← expectAt ts .comma .P30 "expected `,` before the map's value type" "," j
    let (value, j) ← nameAt ts .P30 "expected the map's value type" "map<Key, Value>" j
    let j ← expectAt ts .greater .P30 "expected `>` after the map's value type" ">" j
    return ({ name, body := .list value false, mapItems := some (key, value) }, j)
  let isSet := ts[i]? == some (.word, "set") && isAt ts .less (i + 1)
  let (body, i) ← bodyAt ts i
  -- `in` and a number start a range; `in type` starts a platform's next type.
  let numberAt (j : Nat) : Except Error (Name × Nat) := do
    let neg := isAt ts .minus j
    let digits := if neg then j + 1 else j
    match ts[digits]? with
    | some (.word, n) =>
      if !n.isEmpty && n.toList.all (fun c => '0' ≤ c && c ≤ '9') then
        .ok (⟨if neg then "-" ++ n else n, indexPos j⟩, digits + 1)
      else .error (errorAt ts .P36 "expected an integer endpoint" s!"type {name.text}: int in 0..<60" digits)
    | _ => .error (errorAt ts .P36 "expected an integer endpoint" s!"type {name.text}: int in 0..<60" digits)
  let startsNumber := isAt ts .minus (i + 1) ||
    (match ts[i + 1]? with
     | some (.word, w) => !w.isEmpty && w.toList.all (fun c => '0' ≤ c && c ≤ '9')
     | _ => false)
  match body with
  | .stored _ | .list .. =>
    if ts[i]? == some (.word, "in") && startsNumber then do
      let (lo, j) ← numberAt (i + 1)
      if !(isAt ts .dot j && isAt ts .dot (j + 1) && isAt ts .less (j + 2)) then
        throw (errorAt ts .P36 "expected `..<` between the endpoints" s!"type {name.text}: int in 0..<60" j)
      let (hi, k) ← numberAt (j + 3)
      .ok ({ name, body, limits := some (lo, hi), isSet }, k)
    else .ok ({ name, body, isSet }, i)
  | _ => .ok ({ name, body, isSet }, i)

/-- A platform's items, up to `}`: each `in`, `out` or `in out` type, and each
operation, `fn`. `fuel` bounds them. -/
def platformItemsAt (platform : Name) : Nat → Nat → List PlatformItem →
    Except Error (List PlatformItem × Nat)
  | 0, i, _ => .error (errorAt ts .P23 "expected `}` to end the platform" "}" i)
  | fuel + 1, i, acc =>
    match ts[i]? with
    | some (.closeBrace, _) => .ok (acc.reverse, i + 1)
    | some (.word, "fn") => do
      let (op, i) ← contractOpAt ts i
      platformItemsAt platform fuel i (.op op :: acc)
    | some (.word, "in") | some (.word, "out") => do
      let (direction, i) := match ts[i]?, ts[i + 1]? with
        | some (.word, "in"), some (.word, "out") => (Direction.inOut, i + 2)
        | some (.word, "in"), _ => (Direction.in, i + 1)
        | _, _ => (Direction.out, i + 1)
      if ts[i]? == some (.word, "type") then do
        let (t, i) ← typeDeclAt ts i
        platformItemsAt platform fuel i (.type direction t :: acc)
      else .error (errorAt ts .P26 s!"expected `type` after `{direction.name}`"
        s!"{direction.name} type Request: (body: Body)" i)
    | some (.word, "type") => .error (errorAt ts .P26
        "expected `in`, `out` or `in out` before `type`: a platform's type says which way it goes"
        "in type Request: (body: Body)" i)
    | _ => .error (errorAt ts .P23 s!"expected `in`, `out`, `fn` or `}` in `{platform.text}`"
        "fn print(value: any): unit" i)

private def clauseNumberAt (fix : String) (i : Nat) : Except Error (Name × Nat) := do
  let neg := isAt ts .minus i
  let digits := if neg then i + 1 else i
  let some (.word, n) := ts[digits]? | throw (errorAt ts .P31 "expected an integer literal" fix digits)
  if !isNumber n then throw (errorAt ts .P31 "expected an integer literal" fix digits)
  return (⟨if neg then "-" ++ n else n, indexPos i⟩, digits + 1)

private def offsetsAt (fix : String) : Nat → Nat → Except Error (List ClauseOffset × Nat)
  | 0, i => pure ([], i)
  | fuel + 1, i => do
    if isAt ts .plus i || isAt ts .minus i then
      let (n, j) ← clauseNumberAt ts fix (i + 1)
      let (rest, k) ← offsetsAt fix fuel j
      return (⟨isAt ts .minus i, n⟩ :: rest, k)
    else return ([], i)

/-- One optional clause. The lexer already separates punctuation such as `>` and `=`. -/
def clauseAt (keyword : String) (i : Nat) : Except Error (Option Predicate × Nat) := do
  if ts[i]? != some (.word, keyword) then return (none, i)
  let fix := if keyword == "requires" then "requires stock > 0" else "ensures result >= 0"
  let (subject, j) ← nameAt ts .P31 s!"expected a name after `{keyword}`" fix (i + 1)
  -- `ensures result.side >= 1`: a field compared with a literal, told from a field
  -- equality by the number after the comparison.
  let rangedField : Option (Name × Nat) :=
    if keyword == "ensures" && isAt ts .dot j then
      match nameAt ts .P31 "" fix (j + 1) with
      | .ok (out, k) =>
        match offsetsAt ts fix ts.size k with
        | .ok (_, c) =>
          let width := if isAt ts .equals (c + 1) then 2 else 1
          let compares := isAt ts .greater c || isAt ts .less c ||
            (width == 2 && (isAt ts .equals c || isAt ts .bang c))
          let numberNext := isAt ts .minus (c + width) ||
            (match ts[c + width]? with | some (.word, n) => isNumber n | _ => false)
          if compares && numberNext then some (out, k) else none
        | .error _ => none
      | .error _ => none
    else none
  if keyword == "ensures" && isAt ts .dot j && rangedField.isNone then
    let fieldFix := "ensures result.currency == money.currency"
    let (out, k) ← nameAt ts .P31 "expected a result field" fieldFix (j + 1)
    let k ← expectAt ts .equals .P31 "expected equality between fields" fieldFix k
    let k ← expectAt ts .equals .P31 "expected equality between fields" fieldFix k
    let (parameter, k) ← nameAt ts .P31 "expected the input parameter" fieldFix k
    let k ← expectAt ts .dot .P31 "expected an input field" fieldFix k
    let (input, k) ← nameAt ts .P31 "expected an input field" fieldFix k
    let (addend, k) ←
      if isAt ts .plus k then do
        match ts[k + 1]? with
        | some (.word, n) =>
          if !isNumber n then
            let (name, j) ← nameAt ts .P31 "expected an input or integer literal" fieldFix (k + 1)
            pure (some (.parameter name), j)
          else
            let (name, j) ← clauseNumberAt ts fieldFix (k + 1)
            pure (some (.literal name), j)
        | _ =>
          let (name, j) ← clauseNumberAt ts fieldFix (k + 1)
          pure (some (.literal name), j)
      else pure (none, k)
    return (some { subject, comparison := .eq, literal := "", position := input.position,
                   parameter := some parameter, fields := some (out, input), addend }, k)
  let (sumField, addend, field, fieldTail, j) ←
    if let some (out, k) := rangedField then pure (none, none, some out, [], k)
    else if keyword == "requires" && isAt ts .dot j then do
      let (field, k) ← nameAt ts .P31 "expected an input field" fix (j + 1)
      -- `requires money.amount + tip <= …` adds a parameter; a number after `+`,
      -- or no `+`, makes `requires square.side >= 0`, a field compared with a literal.
      let (tail, k) ← pathAt ts ts.size k []
      let sum := tail.isEmpty && isAt ts .plus k &&
        (match ts[k + 1]? with | some (.word, n) => !isNumber n | _ => false)
      if sum then
        let (name, k) ← nameAt ts .P31 "expected the input parameter" fix (k + 1)
        pure (some field, some (FieldAddend.parameter name), none, [], k)
      else pure (none, none, some field, tail, k)
    else pure (none, none, none, [], j)
  let (offsets, j) ← if sumField.isSome then pure ([], j) else offsetsAt ts fix ts.size j
  let inclusive := isAt ts .equals (j + 1)
  let cmp ←
    if isAt ts .greater j then pure (if inclusive then Comparison.ge else .gt)
    else if isAt ts .less j then pure (if inclusive then Comparison.le else .lt)
    else if inclusive && isAt ts .equals j then pure Comparison.eq
    else if inclusive && isAt ts .bang j then pure Comparison.ne
    else throw (errorAt ts .P31 "expected an integer comparison in a predicate" fix j)
  let j := j + if inclusive then 2 else 1
  if keyword == "requires" && field.isNone && sumField.isNone && offsets.isEmpty then
    if let some (.word, n) := ts[j]? then
      if !isNumber n then
        let (parameter, k) ← nameAt ts .P31 "expected the input parameter" fix j
        let (rhsField, k) ← if isAt ts .dot k then do
            let (part, endPos) ← nameAt ts .P31 "expected the parameter field" fix (k + 1)
            pure (some part, endPos)
          else pure (none, k)
        return (some { subject, comparison := cmp, literal := "", position := indexPos j,
                       parameter := some parameter, field := rhsField }, k)
  if keyword == "ensures" && field.isNone then
    if let some (.word, n) := ts[j]? then
      if !isNumber n then
        let (parameter, k) ← nameAt ts .P31 "expected the input parameter" fix j
        return (some { subject, comparison := cmp, literal := "", position := indexPos j,
                       offsets, parameter := some parameter }, k)
  if keyword == "requires" && field.isSome && offsets.isEmpty then
    if cmp == .eq || cmp == .ne then
      match ts[j]? with
      | some (.text, _) | some (.word, _) =>
        let first := ts[j]?.map (·.2) |>.getD ""
        if !isNumber first then
          let (value, k) ← valueAt ts ts.size j
          return (some { subject, comparison := cmp, literal := "", position := indexPos j,
                         field, fieldTail, fieldLiteral := some value }, k)
      | _ => pure ()
  let (n, k) ← clauseNumberAt ts fix j
  return (some { subject, comparison := cmp, literal := n.text, position := n.position,
                 offsets, sumField, addend, field, fieldTail }, k)

private def clausesAt (keyword : String) : Nat → Nat → Except Error (List Predicate × Nat)
  | 0, i => pure ([], i)
  | fuel + 1, i => do
    let (clause, j) ← clauseAt ts keyword i
    match clause with
    | none => return ([], i)
    | some c =>
      let (rest, k) ← clausesAt keyword fuel j
      return (c :: rest, k)

/-- Whether a guarantee's text ends here: the next clause, or the body. -/
private def clauseEndsAt (i : Nat) : Bool :=
  ts[i]? == some (.word, "requires") || ts[i]? == some (.word, "ensures") || isAt ts .openBrace i

/-- The guarantees in a clause form of their own, up to the first one written as an
expression: one the clause forms do not read, or read only in part. -/
private def formGuaranteesAt (params : List String) : Nat → Nat → Except Error (List Predicate × Nat)
  | 0, i => pure ([], i)
  | fuel + 1, i =>
    match clauseAt ts "ensures" i with
    | .ok (some c, j) =>
      -- A name on the right is the input only when it is a parameter; else a tag.
      let input := c.fields.isSome || c.parameter.all (params.contains ·.text)
      if clauseEndsAt ts j && input then do
        let (rest, k) ← formGuaranteesAt params fuel j
        return (c :: rest, k)
      else pure ([], i)
    | .ok (none, _) => pure ([], i)
    | .error _ => pure ([], i)

/-- A guarantee written as expressions: `ensures left <= right`, comparisons joined
by `and` and `or`, and perhaps `when` and the condition it applies under, or `for` and
the list it is about every item of, or those `when` a condition holds. -/
private def claimAt (i : Nat) : Except Error (Claim × Nat) := do
  let (holds, j) ← disjunctionAt ts ts.size (i + 1)
  if ts[j]? == some (.word, "when") then
    let (given, k) ← disjunctionAt ts ts.size (j + 1)
    return ({ holds, given := some given, keyword := indexPos i }, k)
  else if ts[j]? == some (.word, "for") then
    let example_ := "ensures result >= row.day for row in rows"
    let (item, k) ← nameAt ts .P36 "expected an item name after `for`" example_ (j + 1)
    if ts[k]? != some (.word, "in") then
      throw (errorAt ts .P36 "expected `in` after the item name" example_ k)
    let (collection, k) ← valueAt ts ts.size (k + 1)
    match collection with
    | .path .. =>
      let each := some ⟨item, collection⟩
      if ts[k]? == some (.word, "when") then
        let (given, k) ← disjunctionAt ts ts.size (k + 1)
        return ({ holds, given := some given, each, keyword := indexPos i }, k)
      else return ({ holds, each, keyword := indexPos i }, k)
    | _ => throw (errorAt ts .P36 "expected the name of a list after `in`" example_ (j + 3))
  else return ({ holds, keyword := indexPos i }, j)

/-- The guarantees written as expressions, each after `ensures`. -/
private def claimsAt : Nat → Nat → Except Error (List Claim × Nat)
  | 0, i => pure ([], i)
  | fuel + 1, i =>
    if ts[i]? == some (.word, "ensures") then do
      let (c, j) ← claimAt ts i
      let (rest, k) ← claimsAt fuel j
      return (c :: rest, k)
    else pure ([], i)

/-- A function, from `fn`: `fn name(params): Type [needs] { steps return value }`. -/
def fnAt (entry : Bool) (i : Nat) : Except Error (Decl × Nat) := do
  let (receiver, i) ← if isAt ts .openParen (i + 1) then do
      let (value, j) ← nameAt ts .P2 "expected the name of the value the function belongs to"
        "fn (money: Money) doubled(): Money { … }" (i + 2)
      let j ← expectAt ts .colon .P3 s!"expected `:` after `{value.text}`" s!"({value.text}: Money)" j
      let (type, j) ← nameAt ts .P4 "expected the type the function belongs to"
        s!"({value.text}: Money)" j
      let j ← expectAt ts .closeParen .P17 s!"expected `)` after `{type.text}`" s!"({value.text}: {type.text})" j
      .ok (some ({ name := value, type } : ParamDecl), j - 1)
    else .ok (none, i)
  let (short, i) ← nameAt ts .P2 "expected the function's name after `fn`"
    "fn main(): ExitCode { return 0 }" (i + 1)
  let name : Name := match receiver with
    | some recv => ⟨methodKey recv.type.text short.text, short.position⟩
    | none => short
  let i ← expectAt ts .openParen .P17 s!"expected `(` after `{name.text}`" s!"fn {name.text}()" i
  let (params, i) ←
    if isAt ts .closeParen i then .ok ([], i + 1) else paramsAt ts name ts.size i []
  let i ← expectAt ts .colon .P3 "expected `:` after the parameters" s!"fn {name.text}(): ExitCode" i
  let (result, i) ← nameAt ts .P4 "expected what the function returns after `:`"
    s!"fn {name.text}(): ExitCode" i
  let (needs, i) ← match ts[i]? with
    | some (.word, "needs") => do
      let i ← expectAt ts .openBrace .P18 "expected `{` after `needs`" "needs { Console }" (i + 1)
      needsAt ts ts.size i []
    | _ => .ok ([], i)
  let (unwraps, i) ←
    if ts[i]? == some (.word, "unwraps") then unwrapsAt ts ts.size (i + 1) [] else .ok ([], i)
  let (requirements, i) ← clausesAt ts "requires" ts.size i
  let (relations, pre) := requirements.partition (·.parameter.isSome)
  let paramNames := (receiver.map (·.name.text)).toList ++ params.map (·.name.text)
  let (post, i) ← formGuaranteesAt ts paramNames ts.size i
  let (claims, i) ← claimsAt ts ts.size i
  if ts[i]? == some (.word, "unwraps") then
    throw (errorAt ts .P39 "write `unwraps` before `requires` and `ensures`"
      "unwraps Minute requires minute < 59" i)
  if ts[i]? == some (.word, "requires") || ts[i]? == some (.word, "ensures") then
    throw (errorAt ts .P31 "write every `requires` before the `ensures` clauses"
      "requires stock > 0 ensures result >= 0" i)
  if ts[i]? == some (.word, "promises") || ts[i]? == some (.word, "assumes") then
    throw (errorAt ts .P38 s!"`{(ts[i]?.map (·.2)).getD ""}` belongs to a platform's operation; a function states what it guarantees with `ensures`"
      "ensures result >= 0" i)
  let i ← expectAt ts .openBrace .P19 "expected `{` to start the function's body"
    s!"fn {name.text}(): {result.text} \{ return 0 }" i
  let (steps, returnValue, i) ← stepsAt ts ts.size i []
  match receiver with
  | some recv =>
    let f : FnDecl := { entry, name, params := recv :: params, result, needs, relations, pre, post, claims, steps, returnValue }
    .ok (.fn { f with unwraps, method := true }, i)
  | none => .ok (.fn { entry, name, params, result, needs, relations, pre, post, claims, steps, returnValue, unwraps }, i)

/-- One declaration, at a keyword. -/
def declAt (i : Nat) : Except Error (Decl × Nat) :=
  match ts[i]? with
  | some (.word, "type") => do
    let (t, i) ← typeDeclAt ts i
    .ok (.type t, i)
  | some (.word, "platform") => do
    let (name, i) ← nameAt ts .P2 "expected the platform's name after `platform`"
      "platform Console { fn print(value: any): unit }" (i + 1)
    let i ← expectAt ts .openBrace .P23 s!"expected `\{` after `{name.text}`"
      s!"platform {name.text} \{ fn print(value: any): unit }" i
    let (items, i) ← platformItemsAt ts name ts.size i []
    .ok (.platform { name, items }, i)
  | some (.word, "let") => do
    let (name, i) ← nameAt ts .P2 "expected the value's name after `let`" "let room: Celsius = 25" (i + 1)
    let i ← expectAt ts .colon .P3 "expected `:` after the value's name"
      s!"let {name.text}: Celsius = 25" i
    let (type, i) ← nameAt ts .P4 "expected the value's type after `:`"
      s!"let {name.text}: Celsius = 25" i
    let i ← expectAt ts .equals .P5 "expected `=` after the value's type"
      s!"let {name.text}: {type.text} = 25" i
    let (value, i) ← valueAt ts ts.size i
    .ok (.value { name, type, value }, i)
  | some (.word, "op") => do
    let (type, i) ← nameAt ts .P2 "expected the type's name after `op`" "op Meters: +" (i + 1)
    let i ← expectAt ts .colon .P3 "expected `:` after the type's name" s!"op {type.text}: +" i
    let (first, i) ← opSymAt ts i
    if isAt ts .openParen i && (first.op.onList || first.op.isComparison) then
      .error (errorAt ts .P12 "expected `+` or `-` to define an operation" "+" (i - 1))
    else if isAt ts .openParen i then do
      let (left, i) ← nameAt ts .P13 "expected a parameter's name"
        s!"op {type.text}: {first.op.symbol} (a, b) = …" (i + 1)
      let i ← expectAt ts .comma .P14 "expected `,` after the first parameter"
        s!"({left.text}, b)" i
      let (right, i) ← nameAt ts .P13 "expected a parameter's name" s!"({left.text}, b)" i
      let i ← expectAt ts .closeParen .P14 "expected `)` after the second parameter"
        s!"({left.text}, {right.text})" i
      let i ← expectAt ts .equals .P15 "expected `=` after the parameters"
        s!"({left.text}, {right.text}) = …" i
      let (body, i) ← valueAt ts ts.size i
      .ok (.op { type, form := .defined first left right body }, i)
    else do
      let (rest, i) ← moreOpsAt ts ts.size i []
      .ok (.op { type, form := .short (first :: rest) }, i)
  | some (.word, "fn") => fnAt ts false i
  | some (.word, "test") => testAt ts i
  | some (.word, "import") =>
    .error (errorAt ts .P32 "imports come before every declaration" "move it to the top of the file" i)
  | some (.word, "entry") =>
    if isAt ts .word (i + 1) && ts[i + 1]? == some (.word, "fn") then fnAt ts true (i + 1)
    else .error (errorAt ts .P2 "expected `fn` after `entry`" "entry fn main(): ExitCode { return 0 }" (i + 1))
  | _ => .error (errorAt ts .P1 "expected `type`, `let`, `op`, `fn`, `entry`, `platform` or `test`"
      "type Celsius: int" i)

/-- The names an import takes, after `{`: each after `,`, then `}`. -/
def importNamesAt (module : String) : Nat → Nat → List Name → Except Error (List Name × Nat)
  | 0, i, _ => .error (errorAt ts .P33 "expected `}`" "}" i)
  | fuel + 1, i, acc => do
    let (name, i) ← nameAt ts .P33 s!"expected a name to take from `{module}`" s!"import {module} \{ Circle }" i
    if isAt ts .comma i then importNamesAt module fuel (i + 1) (name :: acc)
    else
      let i ← expectAt ts .closeBrace .P33 "expected `,` or `}` after a name" ", or }" i
      .ok ((name :: acc).reverse, i)

/-- The rest of a file's name, each part after `.`. -/
def modulePathAt : Nat → Nat → List Name → Except Error (List Name × Nat)
  | 0, i, acc => .ok (acc.reverse, i)
  | fuel + 1, i, acc =>
    if isAt ts .dot i then do
      let (part, i) ← nameAt ts .P33 "expected a name after `.`" "import std.lists { count }" (i + 1)
      modulePathAt fuel i (part :: acc)
    else .ok (acc.reverse, i)

/-- One import, from `import`: `import std.lists { count }`. -/
def importAt (i : Nat) : Except Error (Import × Nat) := do
  let (first, i) ← nameAt ts .P33 "expected a file's name after `import`" "import shapes { Circle }" (i + 1)
  let (rest, i) ← modulePathAt ts ts.size i []
  let path := first :: rest
  let module := ".".intercalate (path.map (·.text))
  let i ← expectAt ts .openBrace .P33 s!"expected `\{` and the names to take from `{module}`"
    s!"import {module} \{ Circle }" i
  let (names, i) ← importNamesAt ts module ts.size i []
  .ok ({ path, names }, i)

/-- The imports at the start of a file. -/
def importsAt : Nat → Nat → List Import → Except Error (List Import × Nat)
  | 0, i, acc => .ok (acc.reverse, i)
  | fuel + 1, i, acc =>
    if ts[i]? == some (.word, "import") then do
      let (imp, i) ← importAt ts i
      importsAt fuel i (imp :: acc)
    else .ok (acc.reverse, i)

/-- Declarations from this index to the end. `fuel` bounds them. -/
def declsAt : Nat → Nat → List Decl → Except Error (List Decl)
  | 0, _, acc => .ok acc.reverse
  | fuel + 1, i, acc =>
    if i < ts.size then do
      let (decl, j) ← declAt ts i
      declsAt fuel j (decl :: acc)
    else .ok acc.reverse
end


/-- Read significant tokens into a file, positions given as token indices. A quote
that no quote closes on its line is refused first (P25), as the lexer found it. -/
def parseToks (ts : Array Tok) : Except Error File :=
  match ts.toList.findIdx? (·.1 == .quote) with
  | some i => .error (errorAt ts .P25 "a text literal with no closing `\"` on its line" "\"hello\"" i)
  | none => do
    let (imports, i) ← importsAt ts ts.size 0 []
    let decls ← declsAt ts ts.size i []
    .ok { imports, decls, endsAt := indexPos ts.size }

/-- Tokens the grammar reads hold no quote that no quote closes. -/
theorem parseToks_no_quote (ts : Array Tok) (g : File) (h : parseToks ts = .ok g) :
    ∀ t ∈ ts.toList, t.1 ≠ .quote := by
  unfold parseToks at h
  split at h
  · cases h
  · rename_i hn
    intro t ht hq
    have := List.findIdx?_eq_none_iff.mp hn t ht
    simp [hq] at this

/-- The significant lexemes: no whitespace. -/
def significant (lexemes : List Lexeme) : List Lexeme :=
  lexemes.filter (·.kind != .whitespace)

-- Build one index per parse. The same fallback covers errors at end of input.
private def resolvePosition (index : Array Lexeme) (endOfText p : Position) : Position :=
  (index[p.column]?.map (·.position)).getD endOfText

theorem resolvePosition_eq (tokens : List Lexeme) (e p : Position) :
    resolvePosition tokens.toArray e p = (tokens[p.column]?.map (·.position)).getD e := by
  simp [resolvePosition]

/-- Read lexemes into a file: their significant tokens, by kind and text, with each
token index then replaced by where that token starts, or `endOfText` past the last. -/
def parseTokens (lexemes : List Lexeme) (endOfText : Position) : Except Error File :=
  let sig := significant lexemes
  let resolve := resolvePosition sig.toArray endOfText
  match parseToks (sig.map fun l => (l.kind, l.text)).toArray with
  | .ok file => .ok (file.mapPositions resolve)
  | .error e => .error { e with position := resolve e.position }

end ButtermilkText
