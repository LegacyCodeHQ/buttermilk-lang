import Buttermilk.Sets
import ButtermilkText.Cst
import ButtermilkText.Grammar

/-!
# Reading text into a CST

Text to a concrete syntax tree that keeps every character, whitespace included
(notebook: reference/formatting). The text is lexed into runs, and the grammar reads
its significant tokens into the AST, or refuses the text with the first reading
error it meets. The AST says how each declaration is built, so it gives the tree's
shape: which nodes there are, and which tokens each holds. The runs are then poured
into that shape, in order.
-/

namespace ButtermilkText

open Buttermilk

-- #region shape

/-- The shape of a tree: where its nodes are, and where each significant token goes. -/
inductive Shape where
  /-- One significant token. -/
  | token
  /-- A node, and the shapes inside it. -/
  | node (kind : NodeKind) (children : List Shape)

/-- Shapes with a separator token, such as `,` or `|`, between each two. -/
def sepBy : List Shape → List Shape
  | [] => []
  | [s] => [s]
  | s :: rest => s :: .token :: sepBy rest

/-- `(x: Meters, y: Meters)`. -/
def partsShape (parts : List PartDecl) : Shape :=
  .node .parts (.token :: sepBy (parts.map fun _ => .node .part [.token, .token, .token]) ++ [.token])

/-- What follows a type's `:`. -/
def bodyShape : TypeBody → List Shape
  | body@(.stored _) =>
    if body.predicateItem?.isSome then [.node .predicateType [.token, .token, .token, .token]] else [.token]
  | .parts parts => [partsShape parts]
  | .choices choices =>
    [.node .choices (sepBy (choices.map fun c =>
      .node .choice (.token :: if c.parts.isEmpty then [] else [partsShape c.parts])))]
  | .range _ => [.node .rangeType [.token, .token, .token, .token]]
  | .list _ nonEmpty =>
    [.node .listType ([.token, .token, .token, .token] ++ if nonEmpty then [.token] else [])]

def typeBodyShape (t : TypeDecl) : List Shape :=
  if t.mapItems.isSome then [.node .mapType [.token, .token, .token, .token, .token, .token]]
  else bodyShape t.body

/-- A type's range, `in 0..<60`: `in`, each endpoint, and `..<` between them. -/
def limitsShape : Option (Name × Name) → List Shape
  | none => []
  | some (lo, hi) =>
    let endpoint := fun (n : Name) => if n.text.startsWith "-" then Shape.node .negative [.token, .token] else .token
    [.node .limits [.token, endpoint lo, .token, .token, .token, endpoint hi]]

private def updateShape (kind : NodeKind) (boundFirst : Bool) (call yes no : Shape) : Shape :=
  let miss := Shape.node .matchArm [.token, .token, .token, no]
  let matched := Shape.node .matchArm [.token, .token, .token, .token, .token, .token, yes]
  .node kind ([call, .token] ++ (if boundFirst then [matched, miss] else [miss, matched]) ++ [.token])

mutual
/-- A value's shape. -/
def valueShape : Value → Shape
  | .decimal digits _ => .node .decimal (if digits.startsWith "-" then [.token, .token, .token, .token] else [.token, .token, .token])
  | .number digits _ => if digits.startsWith "-" then .node .negative [.token, .token] else .token
  | .text .. => .token
  | .parts fields _ => fieldsShape fields
  | .tag _ fields => .node .tagValue (.token :: if fields.isEmpty then [] else [fieldsShape fields])
  | .path _ parts => if parts.isEmpty then .token else .node .path (.token :: parts.flatMap fun _ => [.token, .token])
  | .binary op left right =>
    let operation := Shape.node .binary [valueShape left, .token, valueShape right]
    if op.grouped then .node .group [.token, operation, .token] else operation
  | .call ⟨"#typed count", _⟩ [.path _ [], argument] =>
    .node .typedCount [.token, .token, .token, .token, .token, valueShape argument, .token]
  | .call name [param, type, condition] =>
    if name.text == predicateLambdaName then
      .node .predicateLambda ([.token, .token, valueShape param, .token, valueShape type, .token, .token] ++
        joinedShapes condition ++ [.token])
    else .node .call ([.token, .token] ++ sepBy (argShapes [param, type, condition]) ++ [.token])
  | .call _ arguments => .node .call ([.token, .token] ++ sepBy (argShapes arguments) ++ [.token])
  | .convert _ value => .node .call [.token, .token, valueShape value, .token]
  | .range left right _ => .node .rangeValue [valueShape left, .token, .token, .token, valueShape right]
  | .list items _ => .node .listValue ([.token] ++ sepBy (argShapes items) ++ [.token])
  | .listAppend target item _ _ =>
    .node .methodCall [valueShape target, .token, .token, .token, valueShape item, .token]
  | .method target fn [.parts fields _] _ =>
    if fn.text == copyName then
      .node .copyValue ([.token, valueShape target, .token] ++ sepBy (fieldShapes fields) ++ [.token])
    else .node .methodCall [valueShape target, .token, .token, .token, fieldsShape fields, .token]
  | .method target _ arguments _ =>
    .node .methodCall ([valueShape target, .token, .token, .token] ++ sepBy (argShapes arguments) ++ [.token])
  | .matchValue _ rest arms _ =>
    let subject := if rest.isEmpty then .token else Shape.node .path (.token :: rest.flatMap fun _ => [.token, .token])
    .node .matchValue ([.token, subject, .token] ++ armShapes arms ++ [.token])
  | .matchCall _ args arms _ =>
    let subject := Shape.node .call ([.token, .token] ++ sepBy (argShapes args) ++ [.token])
    .node .matchValue ([.token, subject, .token] ++ armShapes arms ++ [.token])
  | .forValue _ collection _ _ initial body _ =>
    .node .forValue [.token, .token, .token, valueShape collection, .token, .token, .token,
      valueShape initial, branchShape body]
  | .ifValue op (.call _ arguments) (.path _ []) "#map lookup" matched missing _ =>
    updateShape .lookupValue op.grouped
      (.node .call ([.token, .token] ++ sepBy (argShapes arguments) ++ [.token]))
      (branchShape matched) (branchShape missing)
  | .ifValue op (.call _ arguments) (.path _ []) "#collection insertion" inserted present _ =>
    updateShape .insertionValue op.grouped
      (.node .call ([.token, .token] ++ sepBy (argShapes arguments) ++ [.token]))
      (branchShape inserted) (branchShape present)
  | .ifValue op (.call ⟨"removeItem", _⟩ (_ :: arguments)) (.path _ []) "#list removal" yes no _ =>
    updateShape .removalValue op.grouped
      (.node .call ([.token, .token, .token, .token, .token] ++ sepBy (argShapes arguments) ++ [.token]))
      (branchShape yes) (branchShape no)
  | .ifValue op (.call _ arguments) (.path _ []) "#list removal" yes no _ =>
    updateShape .removalValue op.grouped
      (.node .call ([.token, .token] ++ sepBy (argShapes arguments) ++ [.token]))
      (branchShape yes) (branchShape no)
  | .ifValue _ (.call ⟨"#predicateTest", _⟩ [application]) _ _ yes no _ =>
    .node .ifValue [.token, valueShape application, branchShape yes, .token, branchShape no]
  | .ifValue op left right operandType yes no _ =>
    .node .ifValue ([.token] ++
      (if operandType == joinedType then
         if op.grouped then [.node .group ([.token] ++ joinedShapes left ++ [.token])] else joinedShapes left
       else [.node .comparison ([valueShape left] ++ List.replicate op.op.symbol.length .token ++ [valueShape right])]) ++
      [branchShape yes, .token, branchShape no])

/-- A joined condition's comparisons, with `and` or `or` between each two, from the
value `IfCondition.value` gives it: after `and` the second side is where the first
holds, after `or` where it fails, and the other branch is a number. -/
def joinedShapes : Value → List Shape
  | .ifValue op left right operandType ⟨_, yes⟩ ⟨_, no⟩ _ =>
    let first := match left with
      | .call ⟨"#predicateTest", _⟩ [application] => [valueShape application]
      | comparisonLeft =>
        if operandType == joinedType then
          if op.grouped then [.node .group ([.token] ++ joinedShapes comparisonLeft ++ [.token])] else joinedShapes comparisonLeft
        else [.node .comparison ([valueShape comparisonLeft] ++ List.replicate op.op.symbol.length .token ++ [valueShape right])]
    match yes, no with
    | .number .., .number .. => first
    | second, .number .. => first ++ [.token] ++ joinedShapes second
    | _, second => first ++ [.token] ++ joinedShapes second
  | _ => []

def branchShape : ConditionalBranch Value → Shape
  | ⟨none, value⟩ => valueShape value
  | ⟨some steps, value⟩ => .node .matchBlock ([.token] ++ stepShapes steps ++ [valueShape value, .token])

def armShapes : List (MatchArm Value) → List Shape
  | [] => []
  | ⟨_, none, value⟩ :: arms =>
    .node .matchArm [.token, .token, .token, valueShape value] :: armShapes arms
  | ⟨_, some steps, value⟩ :: arms =>
    .node .matchArm [.token, .token, .token,
      .node .matchBlock ([.token] ++ stepShapes steps ++ [valueShape value, .token])] :: armShapes arms

def stepShapes : List Step → List Shape
  | [] => []
  | step :: steps => stepShape step :: stepShapes steps

/-- Each value a call gives. -/
def argShapes : List Value → List Shape
  | [] => []
  | v :: vs => valueShape v :: argShapes vs

/-- `(x = 0, y = 0)`. -/
def fieldsShape (fields : List (Name × Value)) : Shape :=
  .node .fields (.token :: sepBy (fieldShapes fields) ++ [.token])

/-- Each `name = value`. -/
def fieldShapes : List (Name × Value) → List Shape
  | [] => []
  | (_, value) :: fields => .node .field [.token, .token, valueShape value] :: fieldShapes fields

/-- A step's shape. -/
def stepShape : Step → Shape
  | .bind _ _ value => .node .letStep [.token, .token, .token, .token, .token, valueShape value]
  | .call _ _ arguments =>
    .node .callStep ([.token, .token, .token, .token] ++ sepBy (argShapes arguments) ++ [.token])
  | .ask _ _ _ _ arguments =>
    .node .askStep ([.token, .token, .token, .token, .token, .token, .token, .token, .token] ++
      sepBy (argShapes arguments) ++ [.token])


end

/-- A test's line's shape. -/
def testLineShape : TestLine → Shape
  | .bind _ _ value => .node .letStep [.token, .token, .token, .token, .token, valueShape value]
  | .run _ arguments =>
    .node .runStep ([.token, .token] ++ sepBy (arguments.map valueShape) ++ [.token])
  | .answer _ _ arguments value =>
    .node .answerStep ([.token, .token, .token, .token] ++ sepBy (arguments.map valueShape) ++
      [.token, .token, valueShape value])

/-- Parameters, each `name: Type`, in parentheses. -/
def paramsShape (params : List ParamDecl) : Shape :=
  .node .params ([.token] ++ sepBy (params.map fun _ => .node .param [.token, .token, .token]) ++ [.token])

/-- A condition's shapes: each comparison, and `and` or `or` between them. -/
def conditionShapes : Condition → List Shape
  | .compare l c r => [valueShape l, .token] ++
    (if c == .ge || c == .le || c == .eq || c == .ne then [.token] else []) ++ [valueShape r]
  | .both a b | .either a b => conditionShapes a ++ [.token] ++ conditionShapes b

/-- A contract's operation's shape: `fn print(value: any): unit`, then each
`promises` and `assumes`. -/
def opSigShape (o : ContractOpDecl) : Shape :=
  .node .opSig ([.token, .token, paramsShape o.params, .token, .token] ++
    o.promises.map (fun p => .node .promise ([.token] ++ conditionShapes p.holds)) ++
    o.assumes.map (fun a => .node .assumption [.token, valueShape (.text a.text a.keyword)]))

/-- A platform's item's shape: `in type Request: (body: Body)`, or an operation. -/
def platformItemShape : PlatformItem → Shape
  | .type d t =>
    .node .platformType ((if d == .inOut then [.token, .token] else [.token]) ++
      [.token, .token, .token] ++ typeBodyShape t ++ limitsShape t.limits)
  | .op o => opSigShape o

/-- An import's shape: `import`, the file's name and each further part after `.`,
then the names it takes in braces. -/
def importShape (i : Import) : Shape :=
  .node .importDecl ([.token, .token] ++ (i.path.drop 1).flatMap (fun _ => [.token, .token]) ++ [.token] ++
    sepBy (i.names.map fun _ => .token) ++ [.token])

/-- A comparison has one or two punctuation tokens and a signed literal. -/
def clauseShape (kind : NodeKind) : Option Predicate → List Shape
  | none => []
  | some c => if c.fields.isSome then [.node kind (List.replicate 9 .token ++
      match c.addend with
      | some (.literal n) => [.token, valueShape (.number n.text n.position)]
      | some (.parameter _) => [.token, .token]
      | none => [])]
    else [.node kind ([.token, .token] ++
      (if c.sumField.isSome then List.replicate 4 .token else []) ++
      (List.replicate (2 * (c.field.toList.length + c.fieldTail.length)) .token) ++
      c.offsets.flatMap (fun o => [.token, valueShape (.number o.amount.text o.amount.position)]) ++ [.token] ++
      (if c.comparison == .ge || c.comparison == .le || c.comparison == .eq || c.comparison == .ne then [.token] else []) ++
      [match c.fieldLiteral with
       | some value => valueShape value
       | none => if c.parameter.isSome then .token else valueShape (.number c.literal c.position)])]

/-- A guarantee written as expressions: `ensures`, each comparison with its
comparison's one or two tokens, `and` or `or` between them, and `for` before the
list whose every item it is about, and `when` before the condition it applies under. -/
def claimShape (c : Claim) : Shape :=
  if let some p := c.form then (clauseShape .postcondition (some p)).headD (.node .postcondition []) else
  .node .postcondition ([.token] ++ conditionShapes c.holds ++
    (match c.each with | some e => [.token, .token, .token, valueShape e.collection] | none => []) ++
    (match c.given with | some g => [.token] ++ conditionShapes g | none => []))

/-- A declaration's shape. -/
def declShape : Decl → Shape
  | .type t => .node .typeDecl ([.token, .token, .token] ++ typeBodyShape t ++ limitsShape t.limits)
  | .platform p =>
    .node .platformDecl [.token, .token,
      .node .platformBody ([.token] ++ p.items.map platformItemShape ++ [.token])]
  | .value v => .node .valueDecl [.token, .token, .token, .token, .token, valueShape v.value]
  | .op d =>
    .node .opDecl ([.token, .token, .token] ++
      match d.form with
      | .short ops => sepBy (ops.map fun s => if s.op.isComparison then .node .comparison (List.replicate s.op.symbol.length .token) else .token)
      | .defined _ _ _ body =>
        [.token, .node .params [.token, .token, .token, .token, .token], .token, valueShape body])
  | .fn m =>
    .node .fnDecl ((if m.entry then [.token] else []) ++
      (match m.method, m.params with
        | true, _ :: params =>
          [.token, .node .receiver [.token, .node .param [.token, .token, .token], .token], .token,
            paramsShape params, .token, .token]
        | _, _ => [.token, .token, paramsShape m.params, .token, .token]) ++
      (if m.needs.isEmpty then []
       else [.node .needs ([.token, .token] ++ sepBy (m.needs.map fun _ => .token) ++ [.token])]) ++
      (if m.unwraps.isEmpty then [] else [.node .unwraps (.token :: sepBy (m.unwraps.map fun _ => .token))]) ++
      ((m.pre ++ m.relations).mergeSort (fun a b =>
        a.position.line < b.position.line || (a.position.line == b.position.line && a.position.column ≤ b.position.column))).flatMap
          (fun c => clauseShape .precondition (some c)) ++
      m.post.flatMap (fun c => clauseShape .postcondition (some c)) ++
      m.claims.map claimShape ++
      [.node .body ([.token] ++ m.steps.map stepShape ++
        [.node .returnStep [.token, valueShape m.returnValue], .token])])
  | .test t =>
    .node .testDecl [.token, .token, .node .body ([.token] ++ t.lines.map testLineShape ++ [.token])]
-- #endregion shape

-- #region build-cst
/-- A lexeme as a token. -/
def Lexeme.toCst (l : Lexeme) : Cst := .token l.kind l.text l.position

/-- The whitespace at the start of the lexemes, as tokens, and the rest. -/
def takeWhitespace : List Lexeme → List Cst × List Lexeme
  | [] => ([], [])
  | l :: rest =>
    if l.kind == .whitespace then
      let (ws, rest') := takeWhitespace rest
      (l.toCst :: ws, rest')
    else ([], l :: rest)

mutual
/-- Pour lexemes into a shape: its trees, and the lexemes left over. Whitespace before
a token or a node goes beside it, in the node around it. -/
def build : Shape → List Lexeme → List Cst × List Lexeme
  | .token, lexemes =>
    match takeWhitespace lexemes with
    | (ws, l :: rest) => (ws ++ [l.toCst], rest)
    | (ws, []) => (ws, [])
  | .node kind children, lexemes =>
    let (ws, rest) := takeWhitespace lexemes
    let (trees, rest) := buildAll children rest
    (ws ++ [.node kind trees], rest)

/-- Pour lexemes into shapes, one after another. -/
def buildAll : List Shape → List Lexeme → List Cst × List Lexeme
  | [], lexemes => ([], lexemes)
  | shape :: shapes, lexemes =>
    let (trees, rest) := build shape lexemes
    let (more, rest) := buildAll shapes rest
    (trees ++ more, rest)
end

/-- The CST of lexemes, shaped by the file the grammar read from them. Lexemes left
after the last declaration, whitespace, end the file. -/
def buildCst (file : File) (lexemes : List Lexeme) : Cst :=
  let (trees, rest) := buildAll (file.imports.map importShape ++ file.decls.map declShape) lexemes
  .node .file (trees ++ rest.map Lexeme.toCst)
-- #endregion build-cst

-- #region read-cst
/-- Read a file's text into its CST, or the first reading error. -/
def readCst (text : String) : Except Error Cst :=
  match parseTokens (lex text).1 (lex text).2 with
  | .ok file => .ok (buildCst file (lex text).1)
  | .error e => .error e
-- #endregion read-cst

end ButtermilkText
