import Lean.Data.Json
import ButtermilkText
import Buttermilk

/-!
# The language server

`buttermilk lsp` speaks the Language Server Protocol over standard input and
output (notebook: reference/editors). Everything it answers comes from the
language: errors from `check`, formatting from `format`, and every name with the
declaration it refers to, and its type, from `File.occurrences`. It keeps the text of each open
document, in full, as the editor sends it.

The protocol counts lines from 0 and columns in UTF-16 code units; Lean counts both
from 1, columns in characters. `lspPosition` and `position` convert between them.
-/

namespace ButtermilkLsp

open Lean Buttermilk ButtermilkText

/-- Text without whitespace at either end. -/
def strip (text : String) : String :=
  let drop := fun (cs : List Char) => cs.dropWhile Char.isWhitespace
  String.ofList (drop (drop text.toList).reverse).reverse

/-- The text's lines, without their line breaks. -/
def lines (text : String) : Array String := (text.splitOn "\n").toArray

/-- How many UTF-16 code units a character takes. -/
def utf16 (c : Char) : Nat := if c.val > 0xFFFF then 2 else 1

/-- A position in the text as the protocol writes it. -/
def lspPosition (text : String) (p : Position) : Json :=
  let line := (lines text)[p.line - 1]?.getD ""
  let character := ((line.toList.take (p.column - 1)).map utf16).foldl (· + ·) 0
  Json.mkObj [("line", toJson (p.line - 1)), ("character", toJson character)]

/-- A position the protocol writes, in the text. -/
def position (text : String) (line character : Nat) : Position :=
  let chars := ((lines text)[line]?.getD "").toList
  let rec go : List Char → Nat → Nat → Nat
    | [], _, column => column
    | c :: cs, units, column => if units ≥ character then column else go cs (units + utf16 c) (column + 1)
  ⟨line + 1, go chars 0 1⟩

/-- The range of so many characters from a position. -/
def lspRange (text : String) (p : Position) (length : Nat) : Json :=
  Json.mkObj [("start", lspPosition text p),
    ("end", lspPosition text { p with column := p.column + length })]

/-- The range a name covers. -/
def nameRange (text : String) (name : Buttermilk.Name) : Json := lspRange text name.position name.text.length

/-- The range from the start of the text to its end. -/
def wholeRange (text : String) : Json :=
  let ls := lines text
  let last := ls.size
  Json.mkObj [("start", Json.mkObj [("line", toJson 0), ("character", toJson 0)]),
    ("end", lspPosition text ⟨last, (ls[last - 1]?.getD "").length + 1⟩)]

/-- How many characters an error covers: what it found. -/
def errorLength : Error → Nat
  | { found := .text written, .. } => written.length
  | { found := .within .., .. } => 1
  | { found := .endOfFile, .. } => 0

/-- The errors in the text, as `buttermilk check` finds them: its reading error, an
import's, or every rule error. `sources` are the texts of the files it imports. -/
def errors (text : String) (sources : List (String × String) := []) : List Error :=
  match readProgram text sources with
  | .error es => es
  | .ok program => program.errors

/-- The verifier's checks in this file, when the text reads and type-checks: each
call's requirement and each return guarantee, with its outcome. -/
def verifierChecks (text : String) (sources : List (String × String) := []) :
    List Verification.Check :=
  match readProgram text sources with
  | .error _ => []
  | .ok p =>
    let file := p.combined p.main
    -- Imported declarations keep no positions (line 0): their checks are their file's.
    if (check file).isEmpty then (Verification.checks file).filter (·.position.line != 0) else []

/-- The relational requirements checked at each call in this file, each with
whether it holds, when the text reads and type-checks: `amount <= balance` at
`withdraw(5, 3)`. -/
def relationChecks (text : String) (sources : List (String × String) := []) :
    List (Verification.Relations.CallSite × Bool) :=
  match readProgram text sources with
  | .error _ => []
  | .ok p =>
    let file := p.combined p.main
    if (check file).isEmpty then
      (Verification.Relations.sites file (Verification.checkedRelationClaim file)).filter (·.lhs.position.line != 0) |>.map fun o =>
        (o, Verification.Relations.passes file o)
    else []

/-- A relational requirement as its error words it: `amount <= balance`, or
`start <= now.minute`. -/
def relationText (o : Verification.Relations.CallSite) : String :=
  Verification.describe { o.rule with field := none } ++ ((o.rule.field.map ("." ++ ·.text)).getD "")

/-- The guarantees written as expressions (claims) the verifier proved, by function
name and where their `ensures` is: it ran the function on every input its
requirements accept. Only once the file checks, as for `verifierChecks`. -/
def provedClaims (text : String) (sources : List (String × String) := []) :
    List (String × Position) :=
  match readProgram text sources with
  | .error _ => []
  | .ok p =>
    let file := p.combined p.main
    if !(check file).isEmpty then [] else
    file.fns.flatMap fun f => f.claims.filterMap fun c =>
      if c.keyword.line == 0 then none
      else match Verification.claimOutcome file f c with
        | .proved _ => some (f.name.text, c.keyword)
        | .failed _ => none

/-- Where a clause ends: after its bound, a literal or the input it compares with,
`stock` in `ensures result + 1 == stock`. -/
def clauseEnd (c : Predicate) : Position :=
  if let some a := c.addend then
    { a.written.position with column := a.written.position.column + a.written.text.length }
  else match c.fields, c.parameter with
  | some (_, field), _ => { field.position with column := field.position.column + field.text.length }
  | none, some p => { p.position with column := p.position.column + p.text.length }
  | none, none => { c.position with column := c.position.column + c.literal.length }

/-- The range a clause covers, from its subject to its bound: `stock > 0`. -/
def clauseRange (text : String) (c : Predicate) : Json :=
  Json.mkObj [("start", lspPosition text c.subject.position), ("end", lspPosition text (clauseEnd c))]

/-- The range a relational requirement covers, from its subject to the parameter
or the parameter's field it compares with: `start <= now.minute`. -/
def relationRange (text : String) (o : Verification.Relations.CallSite) : Json :=
  let last := (o.rule.field.orElse fun _ => o.rule.parameter).getD o.rule.subject
  Json.mkObj [("start", lspPosition text o.rule.subject.position),
    ("end", lspPosition text { last.position with column := last.position.column + last.text.length })]

/-- The clause a failed call check broke, for an error at that call: where it is
written, when it is in this file. -/
def brokenClause? (checks : List Verification.Check) (e : Error) : Option Verification.Check :=
  checks.find? fun c => c.kind == .requiresAtCall && c.clause.position.line != 0 &&
    match c.outcome with
    | .failed f => f.id == e.id && f.position == e.position
    | .proved _ => false

/-- A hexadecimal digit's value. -/
def hexValue? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A URI's path with its `%20`-style escapes read. -/
def percentDecode (s : String) : String :=
  let rec go : List Char → ByteArray → ByteArray
    | '%' :: a :: b :: rest, acc =>
      match hexValue? a, hexValue? b with
      | some x, some y => go rest (acc.push (x * 16 + y).toUInt8)
      | _, _ => go (a :: b :: rest) (acc.append "%".toUTF8)
    | c :: rest, acc => go rest (acc.append c.toString.toUTF8)
    | [], acc => acc
  (String.fromUTF8? (go s.toList .empty)).getD s

/-- Where a document is on disk, from its `file:` URI. -/
def pathOf? (uri : String) : Option System.FilePath :=
  if !uri.startsWith "file://" then none
  else
    let decoded := percentDecode (uri.drop 7).toString
    let path :=
      if System.Platform.isWindows then
        match decoded.toList with
        | '/' :: drive :: ':' :: '/' :: _ =>
          if drive.isAlpha then (decoded.drop 1).toString else decoded
        | _ => decoded
      else decoded
    some (System.FilePath.mk path).normalize

/-- The texts of the files a document imports, directly or not, by the name each is
imported by: from its folder, and `std.` ones from the standard library, as `check`
finds them (`loadSources`). An open document's text is read in place of the file's.
A file that cannot be found is left out, for the checker to report (I1). -/
partial def sourcesFor (docs : List (String × String)) (uri text : String) :
    IO (List (String × String)) := do
  let std ← stdFolder
  let folder? := (pathOf? uri).bind (·.parent)
  let read (key : String) : IO (Option String) := do
    let path? : Option System.FilePath :=
      if key.startsWith "std." then some (importPath "." std key)
      else folder?.map (importPath · std key)
    match path? with
    | none => return none
    | some path =>
      match docs.find? (fun (u, _) => pathOf? u == some path.normalize) with
      | some (_, t) => return some t
      | none => return (← (IO.FS.readFile path).toBaseIO).toOption
  let rec go (pending : List String) (acc : List (String × String)) : IO (List (String × String)) := do
    match pending with
    | [] => return acc
    | key :: rest =>
      if acc.any (·.1 == key) then go rest acc
      else
        match ← read key with
        | some t => go (rest ++ (importsOf t).map Buttermilk.Import.module) (acc ++ [(key, t)])
        | none => go rest acc
  go ((importsOf text).map Buttermilk.Import.module) []

/-- The file name a document's URI gives, when it is a `.bm` file on disk: an
unsaved document has no name to check yet. -/
def fileName? (uri : String) : Option String :=
  if uri.startsWith "file:" then
    let name := (uri.splitOn "/").getLast?.getD ""
    if name.endsWith ".bm" then some name else none
  else none

/-- The document's errors: its name's (N1), then its text's. The name's error marks
the start of the file and covers nothing there, since the name is not in the text. -/
def documentErrors (uri text : String) (sources : List (String × String) := []) : List (Error × Nat) :=
  let named := match fileName? uri with
    | some name => (fileNameErrors (stemOf name)).map (·, 0)
    | none => []
  named ++ (errors text sources).map fun e => (e, errorLength e)

/-- The document's errors as the protocol's diagnostics. -/
def diagnostics (uri text : String) (sources : List (String × String) := []) : Json :=
  let checks := verifierChecks text sources
  let relations := relationChecks text sources
  let link := fun (range : Json) (message : String) => [("relatedInformation", Json.arr #[Json.mkObj [
    ("location", Json.mkObj [("uri", toJson uri), ("range", range)]), ("message", toJson message)]])]
  Json.arr ((documentErrors uri text sources).map fun (e, length) =>
    let related := match brokenClause? checks e with
      | some c => link (clauseRange text c.clause) s!"`{c.function}` requires `{Verification.describe c.clause}`"
      | none =>
        match relations.find? fun (o, holds) =>
            !holds && e.id == .K4 && e.position == o.lhs.position && o.rule.position.line != 0 with
        | some (o, _) => link (relationRange text o) s!"`{o.fn}` requires `{relationText o}`"
        | none => []
    Json.mkObj ([("range", lspRange text e.position length), ("severity", toJson 1),
      ("code", toJson e.id.code), ("source", toJson "buttermilk"),
      ("message", toJson s!"{e.message}\nwrite: {e.fix}")] ++ related)).toArray

/-- The names related to the one at a protocol position, if the text reads. -/
def related (text : String) (line character : Nat) : List Buttermilk.Name :=
  match parseProgram text with
  | .ok file => file.relatedNames (position text line character)
  | .error _ => []

/-- What is at a protocol position, if the text reads and something is there. -/
def occurrenceAt? (text : String) (line character : Nat) : Option Occurrence :=
  match parseProgram text with
  | .ok file => file.occurrenceAt? (position text line character)
  | .error _ => none

/-- The escapes in text as written, `\n` in `"a\n"`, each with where it is. -/
def escapes (l : Lexeme) : List Buttermilk.Name :=
  let rec go : List Char → Nat → List Buttermilk.Name
    | '\\' :: c :: rest, column =>
      ⟨String.ofList ['\\', c], ⟨l.position.line, column⟩⟩ :: go rest (column + 2)
    | _ :: rest, column => go rest (column + 1)
    | [], _ => []
  go l.text.toList l.position.column

/-- The escape in text at a protocol position, if there is one. -/
def escapeAt? (text : String) (line character : Nat) : Option Buttermilk.Name :=
  let at_ := position text line character
  let texts := (lex text).1.filter fun l => match l.kind with | .text => true | _ => false
  (texts.flatMap escapes).find? (·.covers at_)

/-- What an escape stands for, for hover. -/
def escapeMeaning : String → String
  | "\\n" => "a line break"
  | "\\t" => "a tab"
  | "\\\"" => "a quote"
  | "\\\\" => "a backslash"
  | _ => "not an escape Buttermilk reads"

/-- The declaration of the name at a protocol position, if a line of the file
declares it. -/
def declarationAt? (text : String) (line character : Nat) : Option Buttermilk.Name :=
  match occurrenceAt? text line character with
  | some { decl := some decl, .. } => if decl.isBuiltin then none else some decl
  | _ => none

/-! ## Messages -/

/-- Read one message: headers, a blank line, and as many bytes as they say. -/
partial def readMessage (stdin : IO.FS.Stream) : IO (Option Json) := do
  let rec headers (length : Option Nat) : IO (Option Nat) := do
    let line ← stdin.getLine
    if line.isEmpty then return none
    let line := strip line
    if line.isEmpty then return length
    match line.splitOn ":" with
    | [key, value] =>
      if (strip key).toLower == "content-length" then headers (strip value).toNat? else headers length
    | _ => headers length
  match ← headers none with
  | none => return none
  | some length =>
    let mut body := ByteArray.empty
    while body.size < length do
      let chunk ← stdin.read (length - body.size).toUSize
      if chunk.isEmpty then return none
      body := body ++ chunk
    match String.fromUTF8? body with
    | none => return none
    | some text => return (Json.parse text).toOption

/-- Write one message. -/
def writeMessage (stdout : IO.FS.Stream) (message : Json) : IO Unit := do
  let body := message.compress
  stdout.putStr s!"Content-Length: {body.utf8ByteSize}\r\n\r\n{body}"
  stdout.flush

/-- A response to a request. -/
def response (id : Json) (result : Json) : Json :=
  Json.mkObj [("jsonrpc", toJson "2.0"), ("id", id), ("result", result)]

/-- A notification. -/
def notification (method : String) (params : Json) : Json :=
  Json.mkObj [("jsonrpc", toJson "2.0"), ("method", toJson method), ("params", params)]

/-! ## Answers -/

/-- What the server can do, for `initialize`. -/
def capabilities : Json :=
  Json.mkObj [
    ("capabilities", Json.mkObj [
      ("textDocumentSync", toJson 1),
      ("documentFormattingProvider", toJson true),
      ("documentHighlightProvider", toJson true),
      ("definitionProvider", toJson true),
      ("typeDefinitionProvider", toJson true),
      ("referencesProvider", toJson true),
      ("renameProvider", toJson true),
      ("hoverProvider", toJson true),
      ("inlayHintProvider", toJson true)]),
    ("serverInfo", Json.mkObj [("name", toJson "buttermilk")])]

/-- The edits that format a text: none when it is already in the layout or cannot
be read. -/
def formatting (text : String) : Json :=
  match ButtermilkText.format text with
  | .ok formatted =>
    if formatted == text then Json.arr #[]
    else Json.arr #[Json.mkObj [("range", wholeRange text), ("newText", toJson formatted)]]
  | .error _ => Json.arr #[]

/-- What hover shows for what is under the cursor: its type, when it is a value,
and the line that declares it, or what the language says a built-in is. -/
def hoverText (text : String) (o : Occurrence) : String :=
  let typed := if o.type.isEmpty then [] else [s!"{o.name.text}: {o.type}"]
  match o.decl with
  | some decl =>
    if decl.isBuiltin then (builtinDescription? decl.text).getD ""
    else
      let line := strip ((lines text)[decl.position.line - 1]?.getD "")
      -- A function's contract, on the lines after its name: what a caller must know.
      let clauses := ((lines text).toList.drop decl.position.line).map strip
        |>.takeWhile (fun l => l.startsWith "requires " || l.startsWith "ensures ")
      let shown := (if typed == [line] then [line] else typed ++ [line]) ++ clauses
      s!"```buttermilk\n{"\n".intercalate (shown.eraseDups)}\n```"
  | none => s!"```buttermilk\n{"\n".intercalate typed}\n```"

/-- The hover answer for what is under the cursor. -/
def hover (text : String) (o : Occurrence) : Json :=
  match hoverText text o with
  | "" => Json.null
  | value => Json.mkObj [("contents", Json.mkObj [("kind", toJson "markdown"),
    ("value", toJson value)])]

/-- The open documents, by URI. -/
abbrev Documents := IO.Ref (List (String × String))

/-- The text of an open document. -/
def text (docs : Documents) (uri : String) : IO String := do
  return ((← docs.get).lookup uri).getD ""

/-- Send a document's errors, its imports loaded. -/
def publish (stdout : IO.FS.Stream) (docs : List (String × String)) (uri text : String) : IO Unit := do
  let sources ← sourcesFor docs uri text
  writeMessage stdout <| notification "textDocument/publishDiagnostics"
    (Json.mkObj [("uri", toJson uri), ("diagnostics", diagnostics uri text sources)])

/-- Keep a document's text, and send its errors; then those of every other open
document that imports something, since what it imports may be this one. -/
def update (stdout : IO.FS.Stream) (docs : Documents) (uri text : String) : IO Unit := do
  docs.modify fun ds => (uri, text) :: ds.filter (·.1 != uri)
  let ds ← docs.get
  publish stdout ds uri text
  for (u, t) in ds do
    if u != uri && !(importsOf t).isEmpty then publish stdout ds u t

/-- A hint as the protocol writes it: a type after a value, a parameter's name
before one, set apart by a space. -/
def inlayHint (text : String) (h : Hint) : Json :=
  match h.kind with
  | .type => Json.mkObj [("position", lspPosition text h.position), ("label", toJson h.label),
      ("kind", toJson 1)]
  | .parameter => Json.mkObj [("position", lspPosition text h.position), ("label", toJson h.label),
      ("kind", toJson 2), ("paddingRight", toJson true)]

/-- The range a check's evidence gives, in words: `at least 1`, `between 1 and 9`. -/
def evidenceText (e : Verification.Evidence) : String :=
  match e.lo, e.hi with
  | some lo, some hi => if hi == lo then s!"{lo}" else s!"between {lo} and {hi}"
  | some lo, none => s!"at least {lo}"
  | none, some hi => s!"at most {hi}"
  | none, none => e.excluded.map (fun n => s!"different from {n}") |>.getD "within the proven bounds"

/-- What a requirement's range describes at a call: the argument, the field a
requirement names, `square.side`, or for a receiver field plus an argument, their sum. -/
def requiredValue (c : Predicate) : String :=
  if c.sumField.isSome then "the sum"
  else if let some f := c.field then s!"`{c.subject.text}.{f.text}`"
  else "the argument"

/-- What a guarantee's range describes: the result, or the field it names, `result.side`. -/
def guaranteedValue (c : Predicate) : String :=
  if let some f := c.field then s!"`{c.subject.text}.{f.text}`" else "its result"

/-- Why a relational requirement holds at a call, in words. -/
def relationDetail : String :=
  "it holds for every value the arguments can take, or the caller requires it too"

/-- A mark at the end of a proved claim's line. -/
def claimHint (text : String) (claim : String × Position) : Json :=
  let (name, at_) := claim
  Json.mkObj [
    ("position", lspPosition text ⟨at_.line, ((lines text)[at_.line - 1]?.getD "").length + 1⟩),
    ("label", toJson "✓ proved"),
    ("tooltip", toJson s!"`{name}` guarantees this for every input its requirements accept: the verifier ran it on each one"),
    ("paddingLeft", toJson true)]

/-- A mark for each check the verifier proved: after a return guarantee's clause,
and at the end of the line of a call whose requirement holds. A failed check has an
error instead. -/
def provedHint (text : String) (c : Verification.Check) : Option Json := do
  let .proved e := c.outcome | none
  let clause := Verification.describe c.clause
  let (at_, label, tooltip) := match c.kind with
    | .ensures =>
      (clauseEnd c.clause,
        "✓ proved", if c.clause.fields.isSome && c.clause.addend.isNone then s!"`{c.function}` guarantees `{clause}` by copying the input field"
        else s!"`{c.function}` guarantees `{clause}`: {guaranteedValue c.clause} is {evidenceText e}")
    | .requiresAtCall =>
      (⟨c.position.line, ((lines text)[c.position.line - 1]?.getD "").length + 1⟩,
        s!"✓ {clause}", s!"`{c.function}` requires `{clause}`: {requiredValue c.clause} is {evidenceText e}")
  return Json.mkObj [("position", lspPosition text at_), ("label", toJson label),
    ("tooltip", toJson tooltip), ("paddingLeft", toJson true)]

/-- A mark at the end of the line of a call whose relational requirement holds. -/
def relationHint (text : String) (check : Verification.Relations.CallSite × Bool) : Option Json :=
  let (o, holds) := check
  if !holds then none else
  let line := o.lhs.position.line
  some (Json.mkObj [
    ("position", lspPosition text ⟨line, ((lines text)[line - 1]?.getD "").length + 1⟩),
    ("label", toJson s!"✓ {relationText o}"),
    ("tooltip", toJson s!"`{o.fn}` requires `{relationText o}`: {relationDetail}"),
    ("paddingLeft", toJson true)])

/-- Where each top-level declaration starts: a declaring keyword outside braces,
`entry fn` at its `entry`. -/
def declStarts (text : String) : List Position :=
  let keywords := ["type", "let", "op", "fn", "entry", "platform", "test", "import"]
  let rec go : List Lexeme → Nat → Bool → List Position
    | [], _, _ => []
    | l :: rest, depth, entry => match l.kind with
      | .openBrace => go rest (depth + 1) false
      | .closeBrace => go rest (depth - 1) false
      | .whitespace => go rest depth entry
      | .word =>
        if depth == 0 && keywords.contains l.text && !(entry && l.text == "fn") then
          l.position :: go rest depth (l.text == "entry")
        else go rest depth false
      | _ => go rest depth false
  go (lex text).1 0 false

/-- Whether one position comes before another. -/
def before (a b : Position) : Bool := a.line < b.line || (a.line == b.line && a.column < b.column)

/-- A range in words: `5`, `1 to 9`, `at least 1`, `at most 9`, `any int`,
`any long`. An end at an `int` or `long` limit is no bound. -/
def boundsText (b : Verification.Bounds) : String :=
  let low := b.lo == intMin || b.lo == longMin
  let high := b.hi == intMax || b.hi == longMax
  if b.lo == b.hi then s!"{b.lo}"
  else if low && high then (if b.hi == longMax then "any long" else "any int")
  else if high then s!"at least {b.lo}"
  else if low then s!"at most {b.hi}"
  else s!"{b.lo} to {b.hi}"

/-- What the verifier knows after the cursor's line, as Lean's infoview shows the
state after a tactic: the ranges known before the first step past that line, in the
same declaration, or before its return when no step is left. With them, each check
on the line and its outcome. -/
def factsAt (text : String) (sources : List (String × String)) (cursor : Position) : Json :=
  match readProgram text sources with
  | .error _ => Json.null
  | .ok p =>
    let file := p.combined p.main
    if !(check file).isEmpty then Json.null else
    let starts := declStarts text
    let start := (starts.filter (!before cursor ·)).getLast?.getD ⟨0, 0⟩
    let stop := starts.find? (before cursor ·)
    let inside := fun (q : Position) => !before q start && stop.all (before q ·)
    let facts := (Verification.facts file).filter (inside ·.1)
    match facts.find? (·.1.line > cursor.line) |>.orElse fun _ => facts.getLast? with
    | none => Json.null
    | some (at_, known) =>
      let checks := (Verification.checks file).filter fun c =>
        c.position.line != 0 && (match c.kind with
          | .ensures => c.clause.position.line | .requiresAtCall => c.position.line) == cursor.line
      let relations := if (check file).isEmpty then
          (Verification.Relations.sites file).filter (·.lhs.position.line == cursor.line) |>.map fun o =>
            (o, Verification.Relations.passes file o)
        else []
      Json.mkObj [
        ("line", toJson (at_.line - 1)),
        ("facts", Json.arr (known.reverse.map fun (n, b) =>
          Json.mkObj [("name", toJson n), ("range", toJson (boundsText b))]).toArray),
        ("checks", Json.arr ((checks.map fun (c : Verification.Check) =>
          let clause := Verification.describe c.clause
          let (what, subject) := match c.kind with
            | .ensures => (s!"`{c.function}` guarantees `{clause}`", guaranteedValue c.clause)
            | .requiresAtCall => (s!"`{c.function}` requires `{clause}`", requiredValue c.clause)
          match c.outcome with
          | .proved e => Json.mkObj [("check", toJson what), ("proved", toJson true),
              ("detail", toJson (if c.clause.fields.isSome && c.clause.addend.isNone then "the result field is copied from the input" else s!"{subject} is {evidenceText e}"))]
          | .failed err => Json.mkObj [("check", toJson what), ("proved", toJson false),
              ("detail", toJson err.message)]) ++
          relations.map fun (p : Verification.Relations.CallSite × Bool) => let (o, holds) := p
            Json.mkObj [("check", toJson s!"`{o.fn}` requires `{relationText o}`"), ("proved", toJson holds),
              ("detail", toJson (if holds then relationDetail else s!"cannot establish `{relationText o}` for `{o.fn}`"))]).toArray)]

/-- The answer to a request, given the open documents. -/
def answer (docs : Documents) (method : String) (params : Json) : IO Json := do
  let uri := (params.getObjValD "textDocument").getObjValD "uri" |>.getStr?.toOption.getD ""
  let pos := params.getObjValD "position"
  let line := (pos.getObjValAs? Nat "line").toOption.getD 0
  let character := (pos.getObjValAs? Nat "character").toOption.getD 0
  let text ← text docs uri
  let location := fun (name : Buttermilk.Name) =>
    Json.mkObj [("uri", toJson uri), ("range", nameRange text name)]
  match method with
  | "initialize" => return capabilities
  | "shutdown" => return Json.null
  | "textDocument/formatting" => return formatting text
  | "textDocument/documentHighlight" =>
    let names := match escapeAt? text line character with
      | some escape => [escape]
      | none => related text line character
    return Json.arr (names.map fun n => Json.mkObj [("range", nameRange text n)]).toArray
  | "textDocument/definition" =>
    return match declarationAt? text line character with
      | some decl => location decl
      | none => Json.null
  | "textDocument/typeDefinition" =>
    return match parseProgram text with
      | .ok file =>
        match file.typeDeclarationAt? (position text line character) with
        | some decl => location decl
        | none => Json.null
      | .error _ => Json.null
  | "textDocument/references" =>
    let withDecl := ((params.getObjValD "context").getObjValAs? Bool "includeDeclaration").toOption.getD true
    let decl := declarationAt? text line character
    let names := (related text line character).filter fun n => withDecl || some n != decl
    return Json.arr (names.map location).toArray
  | "textDocument/rename" =>
    let newName := (params.getObjValAs? String "newName").toOption.getD ""
    let renamable := match declarationAt? text line character with
      | some decl => !(["+", "-"].contains decl.text)
      | none => false
    let names := if renamable then related text line character else []
    let edits := names.map fun n =>
      Json.mkObj [("range", nameRange text n), ("newText", toJson newName)]
    return if edits.isEmpty then Json.null
      else Json.mkObj [("changes", Json.mkObj [(uri, Json.arr edits.toArray)])]
  | "textDocument/hover" =>
    if let some escape := escapeAt? text line character then
      return Json.mkObj [("contents", Json.mkObj [("kind", toJson "markdown"),
        ("value", toJson s!"`{escape.text}`: {escapeMeaning escape.text}")])]
    return match occurrenceAt? text line character with
      | some o => hover text o
      | none => Json.null
  | "buttermilk/facts" =>
    return factsAt text (← sourcesFor (← docs.get) uri text) (position text line character)
  | "textDocument/inlayHint" =>
    let sources ← sourcesFor (← docs.get) uri text
    let proved := (verifierChecks text sources).filterMap (provedHint text) ++
      (relationChecks text sources).filterMap (relationHint text) ++
      (provedClaims text sources).map (claimHint text)
    return match parseProgram text with
      | .ok file => Json.arr ((file.inlayHints.map (inlayHint text)) ++ proved).toArray
      | .error _ => Json.arr #[]
  | _ => throw (IO.userError s!"unknown method {method}")

/-- Answer messages until `exit`. -/
partial def loop (stdin stdout : IO.FS.Stream) (docs : Documents) : IO UInt32 := do
  match ← readMessage stdin with
  | none => return 1
  | some message =>
    let method := (message.getObjValAs? String "method").toOption.getD ""
    let params := message.getObjValD "params"
    match message.getObjVal? "id" |>.toOption with
    | some id =>
      try
        writeMessage stdout (response id (← answer docs method params))
      catch e =>
        writeMessage stdout <| Json.mkObj [("jsonrpc", toJson "2.0"), ("id", id),
          ("error", Json.mkObj [("code", toJson (-32601 : Int)), ("message", toJson (toString e))])]
      loop stdin stdout docs
    | none =>
      let document := params.getObjValD "textDocument"
      let uri := (document.getObjValAs? String "uri").toOption.getD ""
      match method with
      | "exit" => return 0
      | "textDocument/didOpen" =>
        update stdout docs uri ((document.getObjValAs? String "text").toOption.getD "")
      | "textDocument/didChange" =>
        match (params.getObjValD "contentChanges").getArr?.toOption.bind (·.back?) with
        | some change => update stdout docs uri ((change.getObjValAs? String "text").toOption.getD "")
        | none => pure ()
      | "textDocument/didClose" =>
        docs.modify fun ds => ds.filter (·.1 != uri)
        writeMessage stdout <| notification "textDocument/publishDiagnostics"
          (Json.mkObj [("uri", toJson uri), ("diagnostics", Json.arr #[])])
      | _ => pure ()
      loop stdin stdout docs

/-- Run the server on standard input and output. -/
def serve : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout) (← IO.mkRef [])

end ButtermilkLsp
