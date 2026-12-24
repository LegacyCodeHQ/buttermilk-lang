import Buttermilk.Match
import Buttermilk.Names
import Buttermilk.IR
import Buttermilk.MatchLower
import Buttermilk.MatchRun
import Buttermilk.TestRun
import Buttermilk.Check
import ButtermilkText.Command
import ButtermilkText.Parse
import ButtermilkText.Program

namespace ButtermilkTest.Match

open Buttermilk

private def reporterSource : String :=
  "type CommitSha: string\n" ++
  "type TipComparison: inconclusive | compared(head: CommitSha)\n" ++
  "type ComparedHead: unknown | known(sha: CommitSha)\n" ++
  "entry fn comparedHead(comparison: TipComparison): ComparedHead {\n" ++
  "  return match comparison {\n" ++
  "    inconclusive => unknown\n" ++
  "    compared => {\n" ++
  "      let sha: CommitSha = comparison.head\n" ++
  "      known(sha = sha)\n" ++
  "    }\n" ++
  "  }\n" ++
  "}\n"

-- The reader keeps the braces, arm tags, and block steps as written.
#guard ((ButtermilkText.readCst reporterSource).toOption.map (·.write)) == some reporterSource
#guard (ButtermilkText.readCst
    (reporterSource.replace "known(sha = sha)" "return known(sha = sha)")).isOk == false

private def matchErrors (source : String) : List ErrorId :=
  match ButtermilkText.parseProgram source with
  | .ok file =>
    (check file).map (·.id) |>.filter fun id => id == .MA1 || id == .MA2
  | .error error => [error.id]

-- A known subject and both tags pass the shape checks.
#guard matchErrors reporterSource == []
#guard matchErrors (reporterSource.replace "match comparison" "match other") == [.MA1]
#guard matchErrors (reporterSource.replace "    inconclusive => unknown\n" "") == [.MA2]
#guard matchErrors (reporterSource.replace "compared => {" "inconclusive => {") == [.MA2]
#guard matchErrors (reporterSource.replace "compared => {" "unexpected => {") == [.MA2]

-- A call inside an arm is subject to the same cycle check as any other call.
#guard match ButtermilkText.parseProgram
    ("type Mode: enabled | disabled\ntype Message: string\n" ++
     "fn message(mode: Mode): Message {\n" ++
     "  return match mode { enabled => message(mode) disabled => \"skipped\" }\n}\n") with
  | .ok file => (check file).any (·.id == .O8)
  | .error _ => false

-- Contract checks see the value bound in the same arm as the call.
private def contractSource : String :=
  "type Mode: enabled | disabled\ntype Amount: int\n" ++
  "fn positive(value: Amount): Amount requires value > 0 { return value }\n" ++
  "entry fn amount(mode: Mode): Amount {\n" ++
  "  return match mode { enabled => { let local: Amount = 0 positive(local) } disabled => 1 }\n}\n"

private def contractErrors (source : String) : List ErrorId :=
  match ButtermilkText.parseProgram source with
  | .ok file => (verify file).map (·.id)
  | .error error => [error.id]

#guard contractErrors contractSource == [.K4]
#guard contractErrors (contractSource.replace "Amount = 0" "Amount = 1") == []

private def resultContractSource : String :=
  "type Mode: enabled | disabled\ntype Amount: int\n" ++
  "fn positive(value: Amount): Amount requires value > 0 { return value }\n" ++
  "entry fn amount(mode: Mode): Amount {\n" ++
  "  return positive(match mode { enabled => { let amount: Amount = 2 amount } disabled => 1 })\n}\n"

-- A bound on the match's value must cover even an arm the caller might not take.
#guard contractErrors resultContractSource == []
#guard contractErrors (resultContractSource.replace "disabled => 1" "disabled => 0") == [.K4]

-- The public command emits IR only for the checked program.
#guard (ButtermilkText.checkCommand "amount.bm" resultContractSource).exit == 0
#guard (ButtermilkText.irCommand "amount.bm" resultContractSource).exit == 0
#guard (ButtermilkText.irCommand "amount.bm"
  (resultContractSource.replace "disabled => 1" "disabled => 0")).stdout == ""
#guard (ButtermilkText.checkCommand "amount.bm"
  (resultContractSource.replace "disabled => 1" "disabled => 0")).stderr.startsWith "error[K4]"

private def resultGuaranteeSource : String :=
  "type Mode: enabled | disabled\ntype Amount: int\nlet mode: Mode = disabled\n" ++
  "fn positive(value: Amount): Amount requires value > 0 ensures result > 0 {\n" ++
  "  return match mode { enabled => value disabled => 1 }\n}\n"

-- A guarantee about the result of a match is checked across its arms too.
#guard contractErrors resultGuaranteeSource == []
#guard contractErrors (resultGuaranteeSource.replace "disabled => 1" "disabled => 0") == [.K5]

-- A read through the compared arm counts as reading the tagged head part.
#guard match ButtermilkText.parseProgram reporterSource with
  | .ok file => !(check file).any (fun error => error.id == .U3 && error.found == .text "head")
  | .error _ => false

-- A local with the same name as a global supplies the subject in its scope.
#guard match ButtermilkText.parseProgram
    ("type Mode: enabled | disabled\ntype Message: string\nlet mode: Mode = disabled\n" ++
      "entry fn message(): Message { return match mode { enabled => \"on\" disabled => \"off\" } }\n") with
  | .ok file =>
    match file.fnNamed? "message" with
    | some f =>
      decide (evalSourceValue file true 30 [] f.returnValue f.result.text = some (.text "off")) &&
      decide (evalSourceValue file true 30 [("mode", .tag "enabled" [])] f.returnValue f.result.text = some (.text "on"))
    | none => false
  | .error _ => false

private def armTypeErrors (source : String) : List ErrorId :=
  match ButtermilkText.parseProgram source with
  | .ok file => (check file).map (·.id) |>.filter fun id => id == .O7 || id == .V5
  | .error error => [error.id]

#guard armTypeErrors reporterSource == []
#guard armTypeErrors (reporterSource.replace "inconclusive => unknown"
  "inconclusive => known(sha = comparison.head)") == [.O7]
#guard armTypeErrors (reporterSource.replace "inconclusive => unknown" "inconclusive => 0") == [.V5]

-- Reading a same-named binding in another arm does not use this one.
#guard match ButtermilkText.parseProgram
    (reporterSource.replace "inconclusive => unknown"
      "inconclusive => { let sha: CommitSha = \"unused\" unknown }") with
  | .ok file => ((check file).filter (·.id == .U6)).map (·.found) == [.text "sha"]
  | .error _ => false

#guard armTypeErrors (reporterSource.replace "known(sha = sha)"
  ("let older: TipComparison = comparison\n      match older {\n" ++
    "        inconclusive => known(sha = comparison.head)\n" ++
    "        compared => known(sha = older.head)\n      }")) == []

-- The end of a match is also the end of one list item.
private def listSource : String :=
  "type Mode: enabled | disabled\ntype Message: string\ntype Messages: list<Message>\n" ++
  "entry fn messages(mode: Mode): Messages {\n" ++
  "  return [match mode { enabled => \"ready\" disabled => \"skipped\" }, \"done\"]\n}\n"

#guard ((ButtermilkText.readCst listSource).toOption.map (·.write)) == some listSource

-- The entry point receives both choices from its caller and handles both tags.
#guard match ButtermilkText.parseProgram listSource with
  | .ok file => !(check file).any (·.id == .U2)
  | .error _ => false

private def localSource : String :=
  listSource.replace "messages(mode: Mode)" "messages()" |>.replace
    "  return [match" "  let mode: Mode = enabled\n  return [match"

private def choiceErrors (source : String) : List Found :=
  match ButtermilkText.parseProgram source with
  | .ok file => ((check file).filter (·.id == .U2)).map (·.found)
  | .error error => [error.found]

-- The disabled arm handles a tag, but this program only supplies enabled.
#guard choiceErrors localSource == [.text "disabled"]

-- Declaring an operation does not supply values if the program never calls it.
#guard choiceErrors ("platform Modes { fn read(): Mode }\n" ++ localSource) == [.text "disabled"]

-- A called platform can supply a choice inside its answer's parts.
private def platformSource : String :=
  localSource.replace "entry fn messages(): Messages"
    "type Observation: (mode: Mode)\nplatform Modes { fn read(): Observation }\nentry fn messages(): Messages needs { Modes }"
    |>.replace "let mode: Mode = enabled" "let observed: Observation = Modes.read()\n  let mode: Mode = observed.mode"

#guard choiceErrors platformSource == []

-- Recursive reply types can contain other incoming choices.
#guard choiceErrors ("type Mode: enabled | disabled\n" ++
  "type Path: more(rest: Path) | end(mode: Mode)\n" ++
  "entry fn same(path: Path): Path { return path }") == []

-- An operation called inside an arm can be the source of another match's tags.
private def nestedPlatformSource : String :=
  "type Start: go | stay\ntype Mode: enabled | disabled\ntype Message: string\n" ++
  "platform Modes { fn read(): Mode }\n" ++
  "entry fn message(start: Start): Message needs { Modes } {\n" ++
  "  return match start {\n" ++
  "    go => {\n" ++
  "      let mode: Mode = Modes.read()\n" ++
  "      match mode { enabled => \"ready\" disabled => \"skipped\" }\n" ++
  "    }\n" ++
  "    stay => \"skipped\"\n" ++
  "  }\n}\n"

#guard choiceErrors nestedPlatformSource == []

-- Constructing a tag in an arm supplies that choice.
#guard choiceErrors ("type Start: go | stay\ntype Mode: enabled | disabled\n" ++
  "entry fn mode(start: Start): Mode { return match start { go => enabled stay => disabled } }") == []

private def methodSource : String :=
  "type CommitSha: string\n" ++
  "type TipComparison: inconclusive | compared(head: CommitSha)\n" ++
  "fn (sha: CommitSha) normalize(): CommitSha { return sha }\n" ++
  "entry fn head(comparison: TipComparison): CommitSha {\n" ++
  "  return match comparison {\n" ++
  "    inconclusive => comparison.head.normalize()\n" ++
  "    compared => comparison.head.normalize()\n" ++
  "  }\n}\n"

-- A field's method receiver is resolved only in the arm that exposes the field.
#guard match ButtermilkText.parseProgram methodSource with
  | .ok file =>
    match file.fnNamed? "head" with
    | some { returnValue := .matchValue _ [] [fallback, compared] _, .. } =>
      match fallback.result, compared.result with
      | .method _ _ _ fallbackType, .method _ _ _ comparedType =>
        fallbackType == "" && comparedType == "CommitSha"
      | _, _ => false
    | _ => false
  | .error _ => false

-- Platform calls in arm blocks keep their normal step shapes.
private def platformArmSource : String :=
  "platform Console { fn print(value: any): unit }\n" ++
  "type Mode: enabled | disabled\ntype Message: string\n" ++
  "entry fn message(mode: Mode, text: Message): Message needs { Console } {\n" ++
  "  return match mode {\n" ++
  "    enabled => { Console.print(text) text }\n" ++
  "    disabled => \"skipped\"\n" ++
  "  }\n}\n"

#guard match ButtermilkText.parse platformArmSource with
  | .ok file =>
    match file.fns with
    | [{ returnValue := .matchValue subject [] [enabled, disabled] _, .. }] =>
      subject.text == "mode" && disabled.steps.isNone &&
        match enabled.steps with
        | some [.call platform operation [.path argument []]] =>
          platform.text == "Console" && operation.text == "print" && argument.text == "text"
        | _ => false
    | _ => false
  | .error _ => false

private def platformArmErrors (source : String) : List ErrorId :=
  match ButtermilkText.parseProgram source with
  | .ok file => (check file).map (·.id) |>.filter fun id =>
      [.M4, .M6, .M7, .M8, .M9, .M16, .O7, .O9].contains id
  | .error error => [error.id]

-- An entry point can satisfy a need by calling the platform in a single arm.
#guard platformArmErrors platformArmSource == []
#guard platformArmErrors (platformArmSource.replace " needs { Console }" "") == [.M6]
#guard platformArmErrors
  (platformArmSource.replace "entry fn" "fn" |>.replace " needs { Console }" "") == [.M6]
#guard platformArmErrors (platformArmSource.replace "value: any" "value: Mode") == [.M9]
#guard platformArmErrors (platformArmSource.replace "): unit" "): Message") == [.M16]
#guard platformArmErrors (platformArmSource.replace "Console.print(text)" "Console.unknown(text)") == [.M8]
private def answerArmSource : String :=
  platformArmSource.replace "): unit" "): Message" |>.replace
    "Console.print(text) text" "let answer: Message = Console.print(text) answer"

#guard platformArmErrors answerArmSource == []
#guard platformArmErrors (answerArmSource.replace "let answer: Message = Console.print(text) answer"
  "let answer: Mode = Console.print(text) text") == [.O9]

-- The chosen tag also determines which parts may be passed to a platform.
private def platformPartSource : String :=
  "platform Console { fn print(value: Message): unit }\n" ++
  "type Message: string\ntype Mode: disabled | enabled(message: Message)\n" ++
  "entry fn show(mode: Mode): Message needs { Console } {\n" ++
  "  return match mode {\n" ++
  "    enabled => { Console.print(mode.message) mode.message }\n" ++
  "    disabled => \"skipped\"\n" ++
  "  }\n}\n"

#guard platformArmErrors platformPartSource == []
#guard platformArmErrors (platformPartSource.replace "disabled => \"skipped\""
  "disabled => { Console.print(mode.message) \"skipped\" }") == [.O7]

-- A nested match keeps the enclosing function's needs.
private def platformListSource : String :=
  platformArmSource.replace "type Message: string" "type Message: string\ntype Messages: list<Message>"
    |>.replace "): Message needs" "): Messages needs"
    |>.replace "return match" "return [match"
    |>.replace "  }\n}\n" "  }, text]\n}\n"

#guard platformArmErrors platformListSource == []
#guard platformArmErrors (platformListSource.replace " needs { Console }" "") == [.M6]

private def name (text : String) : Name := ⟨text, ⟨1, 1⟩⟩

private def headPart : PartDecl := ⟨name "head", name "CommitSha"⟩

private def traceMatch (subject message : String) : Value :=
  .matchValue (name subject) []
    [⟨name "enabled", some [.call (name "Console") (name message) []], .text message ⟨1, 1⟩⟩,
     ⟨name "disabled", none, .text "skipped" ⟨1, 1⟩⟩] ⟨1, 1⟩

-- The source relation records nested operand effects in order without consulting IR.
example : Source.RunValue { decls := [] } [] 0
    [("first", .tag "enabled" []), ("second", .tag "enabled" [])]
    (.list [traceMatch "first" "one", traceMatch "second" "two"] ⟨1, 1⟩) "Messages"
    [⟨"Console", "one", []⟩, ⟨"Console", "two", []⟩] (.list [.text "one", .text "two"]) := by
  have first : Source.RunValue { decls := [] } [] 0
      [("first", .tag "enabled" []), ("second", .tag "enabled" [])]
      (traceMatch "first" "one") "" [⟨"Console", "one", []⟩] (.text "one") :=
    .matchValue (.local rfl) rfl (.call .nil (.ret .text))
  have second : Source.RunValue { decls := [] } [] 0
      [("first", .tag "enabled" []), ("second", .tag "enabled" [])]
      (traceMatch "second" "two") "" [⟨"Console", "two", []⟩] (.text "two") :=
    .matchValue (.local rfl) rfl (.call .nil (.ret .text))
  exact .list (.cons first (.cons second .nil))

private def choices : List ChoiceDecl :=
  [⟨name "inconclusive", []⟩, ⟨name "compared", [headPart]⟩]

-- All choices are handled, in either order.
example : Buttermilk.Match.Exhaustive choices [name "inconclusive", name "compared"] := by
  decide
example : Buttermilk.Match.Exhaustive choices [name "compared", name "inconclusive"] := by
  decide

-- A missing, duplicate, or unknown tag is rejected.
example : ¬ Buttermilk.Match.Exhaustive choices [name "inconclusive"] := by
  decide
example : ¬ Buttermilk.Match.Exhaustive choices [name "inconclusive", name "compared", name "compared"] := by
  decide
example : ¬ Buttermilk.Match.Exhaustive choices [name "inconclusive", name "unexpected"] := by
  decide

-- Only the compared choice exposes the head part.
#guard (Buttermilk.Match.partsFor choices "compared").map (List.map (·.name.text)) == some ["head"]
#guard (Buttermilk.Match.partsFor choices "inconclusive").map (List.map (·.name.text)) == some []
#guard (Buttermilk.Match.partsFor choices "unknown").isNone

-- The source and IR evaluators can read a selected choice's payload.
example : (Result.tag "compared" [("head", .text "abc")]).project [name "head"] =
    some (.text "abc") := rfl
example : (Result.tag "inconclusive" []).project [name "head"] = none := rfl

private def emptyIR : IR.Program :=
  { source := "match.bm", types := [], operations := [], contracts := [], values := [],
    functions := [] }

private def orderedSource : String :=
  "platform Console { fn print(value: any): unit }\n" ++
  "type Message: string\ntype Mode: disabled | enabled(text: Message)\n" ++
  "type Pair: (first: Message, second: Message)\n" ++
  "fn pair(first: Message, second: Message): Pair { return (first = first, second = second) }\n" ++
  "entry fn combine(first: Mode, second: Mode): Pair needs { Console } {\n" ++
  "  return pair(match first {\n" ++
  "    disabled => \"skipped\" enabled => { Console.print(first.text) first.text }\n" ++
  "  }, match second {\n" ++
  "    disabled => \"skipped\" enabled => { Console.print(second.text) second.text }\n" ++
  "  })\n}\n"

-- Lowering a match in a list preserves its place in the list.
#guard match ButtermilkText.parseProgram listSource with
  | .ok file =>
    let program := IR.lowerSource "list.bm" file
    match program.functions.find? (·.name == "messages") with
    | some f => decide (IR.evalBodyIR program 20 [("mode", .tag "disabled" [])] f.steps f.returnValue =
        some (.list [.text "skipped", .text "done"]))
    | none => false
  | .error _ => false

-- The selected choice supplies the type and value of its part.
#guard match ButtermilkText.parseProgram reporterSource with
  | .ok file =>
    let program := IR.lowerSource "reporter.bm" file
    match program.functions.find? (·.name == "comparedHead") with
    | some f =>
      let env := [("comparison", Result.tag "compared" [("head", .text "abc")])]
      let expected := some (Result.tag "known" [("sha", .text "abc")])
      decide (IR.evalBodyIR program 20 env f.steps f.returnValue = expected)
    | none => false
  | .error _ => false

-- Read actual source, then lower its function instead of constructing select
-- steps manually. Nested function arguments retain their effect order.
#guard match ButtermilkText.parseProgram orderedSource with
  | .ok file =>
    match file.fnNamed? "combine" with
    | some f =>
      let program := IR.lowerSource "match.bm" file
      match program.functions.find? (·.name == f.name.text) with
      | some lowered =>
        decide (IR.runBodyIR program [] lowered.returnValue
          [("first", .tag "enabled" [("text", .text "first")]), ("second", .tag "enabled" [("text", .text "second")])]
          lowered.steps = some ([⟨"Console", "print", [.text "first"]⟩, ⟨"Console", "print", [.text "second"]⟩],
            .parts [("first", .text "first"), ("second", .text "second")])) &&
        decide (IR.runBodyIR program [] lowered.returnValue
          [("first", .tag "disabled" []), ("second", .tag "enabled" [("text", .text "second")])]
          lowered.steps = some ([⟨"Console", "print", [.text "second"]⟩],
            .parts [("first", .text "skipped"), ("second", .text "second")]))
      | none => false
    | none => false
  | .error _ => false

private def selectAt : IR.At := ⟨1, 1⟩

private def selectMessageFor (name subject : String) : IR.Step :=
  let subject := IR.Expr.ref .param subject "Mode"
  let text := IR.Expr.part subject "text" "Message"
  .select name "Message" selectAt subject
    [("enabled", ([.call "Console" "print" selectAt [text]], text)),
     ("disabled", ([], .text "skipped" "Message"))]

private def selectMessage : IR.Step := selectMessageFor "message" "mode"

private def messageResult : IR.Expr := .ref .local "message" "Message"

-- Running an effectful arm records its calls and binds its result; the other
-- arm makes no call, even though both are present in the IR.
#guard decide (IR.runBodyIR emptyIR [] messageResult
    [("mode", .tag "enabled" [("text", .text "ready")])] [selectMessage] =
  some ([⟨"Console", "print", [.text "ready"]⟩], .text "ready"))
#guard decide (IR.runBodyIR emptyIR [] messageResult [("mode", .tag "disabled" [])] [selectMessage] =
  some ([], .text "skipped"))

-- Two selections in a row record effects in the order of their lowered steps.
private def pairResult : IR.Expr :=
  .parts "Pair" [("first", .ref .local "first" "Message"), ("second", .ref .local "second" "Message")]

#guard decide (IR.runBodyIR emptyIR [] pairResult
    [("firstMode", .tag "enabled" [("text", .text "first")]), ("secondMode", .tag "enabled" [("text", .text "second")])]
    [selectMessageFor "first" "firstMode", selectMessageFor "second" "secondMode"] =
  some ([⟨"Console", "print", [.text "first"]⟩, ⟨"Console", "print", [.text "second"]⟩],
    .parts [("first", .text "first"), ("second", .text "second")]))

private def readMessage : IR.Step :=
  .select "message" "Message" selectAt (.ref .param "mode" "Mode")
    [("enabled", ([.ask "answer" "Message" selectAt "Messages" "read" []],
      .ref .local "answer" "Message")),
     ("disabled", ([], .text "skipped" "Message"))]

private def printResult : IR.Step := .call "Console" "print" selectAt [messageResult]

-- The selected arm receives its answer before the following step reads its result.
#guard decide (IR.runBodyIR emptyIR [⟨⟨"Messages", "read", []⟩, .text "ready"⟩] messageResult
    [("mode", .tag "enabled" [])] [readMessage, printResult] =
  some ([⟨"Messages", "read", []⟩, ⟨"Console", "print", [.text "ready"]⟩], .text "ready"))
#guard decide (IR.runBodyIR emptyIR [] messageResult [("mode", .tag "disabled" [])] [readMessage, printResult] =
  some ([⟨"Console", "print", [.text "skipped"]⟩], .text "skipped"))

#guard match IR.runBodyDiag emptyIR [] messageResult [("mode", .tag "enabled" [])] [readMessage] with
  | .error (.noAnswer call) => call.contract == "Messages" && call.operation == "read"
  | _ => false

#guard match IR.runBodyDiag emptyIR [] messageResult [("mode", .tag "disabled" [])] [readMessage] with
  | .ok ([], .text message) => message == "skipped"
  | _ => false

-- The pure runner can evaluate the arm that makes no platform calls.
#guard decide (IR.evalBodyIR emptyIR 10 [("mode", .tag "disabled" [])] [selectMessage] messageResult =
  some (.text "skipped"))

private def comparisonHead (tag : String) (fields : List (String × IR.Expr)) : IR.Expr :=
  .part (.tag "TipComparison" tag fields) "head" "CommitSha"

#guard decide (IR.evalExpr emptyIR 4 [] (comparisonHead "compared" [("head", .text "abc" "CommitSha")]) =
    some (.text "abc"))
#guard decide (IR.evalExpr emptyIR 4 [] (comparisonHead "inconclusive" []) = none)

-- The source semantics reads the selected arm in its own scope.
#guard match ButtermilkText.parseProgram reporterSource with
  | .ok file =>
    match file.fnNamed? "comparedHead" with
    | some f => decide (evalSourceValue file true 30
        [("comparison", .tag "compared" [("head", .text "abc")])] f.returnValue f.result.text =
        some (.tag "known" [("sha", .text "abc")]))
    | none => false
  | .error _ => false

-- Selection follows the tag even when the arms are written in a different order.
#guard (Buttermilk.Match.select [(name "compared", 1), (name "inconclusive", 0)] "compared").map Prod.snd == some 1

private def printMessage (message : String) : StateM (List String) String := do
  modify (· ++ [message])
  pure message

private def exampleArm (message : String) (tag : String) : StateM (List String) (Option String) :=
  Buttermilk.Match.run
    [(name "disabled", pure "skipped"), (name "enabled", printMessage message)] tag

-- Only the selected arm runs, and the first argument finishes before the second.
#guard Id.run (([exampleArm "first" "enabled", exampleArm "second" "enabled"].mapM id).run []) ==
  ([some "first", some "second"], ["first", "second"])
#guard Id.run (([exampleArm "first" "disabled", exampleArm "second" "enabled"].mapM id).run []) ==
  ([some "skipped", some "second"], ["second"])

/-! ## Matching on a part -/

private def partTypes : String :=
  "type Hours: int\ntype Why: waiting(hours: Hours) | stuck\n" ++
  "type State: todo | blocked(why: Why, hours: Hours)\ntype Task: (state: State, hours: Hours)\n" ++
  "type Tasks: list<Task>\nop Hours: +, <\n"

private def onPart : String := partTypes ++
  "entry fn run(task: Task): Hours {\n" ++
  "  return match task.state { todo => task.hours blocked => task.state.hours }\n}\n"

/-- The errors of a program as its author sees them, apart from what nothing uses. -/
private def shownErrors (source : String) : List (ErrorId × Found) :=
  match ButtermilkText.readProgram source [] with
  | .ok program => (program.errors.filter (!ButtermilkText.isUnusedError ·)).map fun e => (e.id, e.found)
  | .error errors => errors.map fun e => (e.id, e.found)

private def boundNames (source : String) : List String :=
  match ButtermilkText.parseProgram source with
  | .ok file => file.fns.flatMap fun f => f.bound.map (·.1.text)
  | .error _ => []

-- The text is kept as written.
#guard ((ButtermilkText.readCst onPart).toOption.map (·.write)) == some onPart
#guard shownErrors onPart == []
#guard boundNames onPart == ["taskState"]

-- A match on a name binds nothing.
#guard boundNames reporterSource == ["sha"]

-- It gives what binding the part first gives, and an unresolved one gives nothing.
private def runTask (read : String → Except Error File) (source : String) (state : Result) : Option Result :=
  match read source with
  | .ok file => (file.fnNamed? "run").bind fun f =>
      evalSourceBody file true 60 [("task", .parts [("state", state), ("hours", .number 3)])]
        f.steps f.returnValue f.result.text
  | .error _ => none

private def boundFirst : String := onPart.replace "  return match task.state { todo => task.hours blocked => task.state.hours }"
  "  let state: State = task.state\n  return match state { todo => task.hours blocked => state.hours }"
private def blocked : Result := .tag "blocked" [("why", .tag "stuck" []), ("hours", .number 7)]

#guard decide (runTask ButtermilkText.parseProgram onPart (.tag "todo" []) = some (.number 3))
#guard decide (runTask ButtermilkText.parseProgram onPart blocked = some (.number 7))
#guard decide (runTask ButtermilkText.parseProgram boundFirst blocked = some (.number 7))
#guard decide (runTask ButtermilkText.parse onPart blocked = none)

private def body (text : String) : String :=
  partTypes ++ "entry fn run(task: Task, tasks: Tasks): Hours {\n" ++ text ++ "\n}\n"

-- Nested, repeated on the same part, in a loop, in a condition and in a call's value.
#guard shownErrors (body ("return match task.state { todo => 1 blocked => " ++
  "match task.state.why { waiting => task.state.why.hours stuck => task.state.hours } }")) == []
#guard shownErrors (body ("return match task.state { todo => match task.state { todo => 1 blocked => 2 } " ++
  "blocked => 3 }")) == []
#guard shownErrors (body ("return for item in tasks with sum = 0 " ++
  "{ match item.state { todo => sum blocked => sum + item.state.hours } }")) == []
#guard shownErrors (body ("return if task.hours < match task.state { todo => 1 blocked => 2 } { 1 } " ++
  "else if task.hours < match task.state { todo => 3 blocked => 4 } { 2 } else { 3 }")) == []

-- A new name differs from every name in the file, a later block's included.
#guard boundNames (body ("let a: Hours = match task.state { todo => 1 blocked => { let taskState: Hours = 2 taskState } }\n" ++
  "return a + match task.state { todo => 1 blocked => 2 }")) == ["taskState2", "a", "taskState", "taskState3"]

-- The parts are read only in the arm that has them, and an error names the path as written.
#guard shownErrors (onPart.replace "todo => task.hours" "todo => task.state.hours") == [(.O7, .text "hours")]
#guard shownErrors (body "let a: Hours = match task.state { todo => 1 blocked => 2 }\nreturn a + task.state.hours") ==
  [(.O7, .text "hours")]
#guard shownErrors (body "return match task.state { todo => 1 blocked => task.state.why }") ==
  [(.O9, .text "task.state.why")]
#guard shownErrors (body ("return match task.state { todo => 1 blocked => " ++
  "match task.state.why { waiting => task.state.why stuck => 2 } }")) == [(.O9, .text "task.state.why")]

-- A part that is missing, or has no choices, and a match with a tag left out.
#guard shownErrors (onPart.replace "match task.state" "match task.nope") == [(.O7, .text "nope")]
#guard shownErrors (onPart.replace "match task.state" "match task.hours") == [(.MA1, .text "task.hours")]
#guard shownErrors (onPart.replace "match task.state" "match job.state") == [(.MA1, .text "job.state")]
#guard shownErrors (onPart.replace "todo => task.hours" "") == [(.MA2, .text "match")]

-- Outside a function there is nowhere to bind the part, so the match is refused.
#guard shownErrors (partTypes ++ "let base: Task = (state = todo, hours = 1)\n" ++
  "let first: Hours = match base.state { todo => 1 blocked => 2 }\nentry fn run(): Hours { return first }\n") ==
  [(.MA1, .text "base.state")]

-- The verifier follows a check on a matched part's own part.
private def partRequirement : String :=
  "type Hours: int\ntype State: todo | blocked(hours: Hours)\ntype Task: (state: State, hours: Hours)\nop Hours: <\n" ++
  "fn plan(hours: Hours): Hours requires hours > 0 { return hours }\n" ++
  "entry fn run(task: Task): Hours {\n  return match task.state { todo => task.hours " ++
  "blocked => if 0 < task.state.hours { plan(task.state.hours) } else { 0 } }\n}\n"

-- Nothing in it is unused, so the verifier runs.
#guard match ButtermilkText.readProgram partRequirement [] with
  | .ok program => program.errors.isEmpty
  | .error _ => false
#guard (shownErrors (partRequirement.replace "if 0 < task.state.hours" "if 0 < task.hours")).map (·.1) == [.K4]

-- Matching on a direct call uses the callee's declared choices and checks its arguments.
private def callSubjectSource : String :=
  "type Key: int\ntype Lookup: found | missing\ntype Decision: proceed | unavailable\nop Key: <\n" ++
  "fn lookup(key: Key): Lookup { return if 1 < key { found } else { missing } }\n" ++
  "entry fn decide(key: Key): Decision {\n" ++
  "  return match lookup(key) { found => proceed missing => unavailable }\n}\n"

#guard (ButtermilkText.readCst callSubjectSource).toOption.map (·.write) == some callSubjectSource
#guard (ButtermilkText.checkCommand "decide.bm" callSubjectSource).exit == 0
#guard matchErrors (callSubjectSource.replace " missing => unavailable" "") == [.MA2]
#guard contractErrors
    (callSubjectSource.replace "entry fn decide" "fn positive(key: Key): Key requires key > 0 { return key }\nentry fn decide"
      |>.replace "lookup(key)" "lookup(positive(0))") == [.K4]
#guard (shownErrors (callSubjectSource.replace "match lookup" "match unknown")).any (·.1 == .F5)
#guard (shownErrors (callSubjectSource.replace "match lookup(key)" "match lookup()")).any (·.1 == .F6)
#guard matchErrors (callSubjectSource.replace "match lookup(key)" "match scalar(key)"
    |>.replace "entry fn decide" "fn scalar(key: Key): Key { return key }\nentry fn decide") == [.MA1]

-- The implicit binding does not cover the written call in editor name lookup.
#guard match ButtermilkText.parseProgram callSubjectSource with
  | .ok file => ((file.occurrenceAt? ⟨7, 16⟩).bind (·.decl)).map (·.text) == some "lookup"
  | .error _ => false

-- An arm cannot use or accidentally capture the generated name.
private def accidentalBinding : String :=
  callSubjectSource.replace "found => proceed" "found => lookupResult" |>.replace
    "entry fn decide(key: Key): Decision" "entry fn decide(key: Key): Lookup" |>.replace
    "missing => unavailable" "missing => missing" |>.replace "type Decision: proceed | unavailable\n" ""

#guard boundNames accidentalBinding == ["lookupResult2"]
#guard (ButtermilkText.checkCommand "decide.bm" accidentalBinding).exit == 1

-- An effect in the call's argument runs once and after the earlier argument of pair.
private def orderedCallSubject : String :=
  orderedSource.replace "entry fn combine"
    "fn classify(text: Message): Mode { return enabled(text = text) }\nentry fn combine" |>.replace
    "}, match second {\n    disabled => \"skipped\" enabled => { Console.print(second.text) second.text }\n  })"
    ("}, match classify(match second {\n" ++
      "    disabled => \"skipped\" enabled => { Console.print(second.text) second.text }\n" ++
      "  }) { disabled => \"bad\" enabled => \"done\" })")

private def callTrace (source : String) (first second : Result) :
    Option (List Call × Result) := do
  let file ← (ButtermilkText.parseProgram source).toOption
  if !(check file).isEmpty then none else do
    let program := IR.lowerSource "match.bm" file
    let f ← program.functions.find? (·.name == "combine")
    IR.runBodyIR program [] f.returnValue [("first", first), ("second", second)] f.steps

private def enabled (text : String) : Result := .tag "enabled" [("text", .text text)]

#guard decide (callTrace orderedCallSubject (enabled "first") (enabled "second") =
  some ([⟨"Console", "print", [.text "first"]⟩, ⟨"Console", "print", [.text "second"]⟩],
    .parts [("first", .text "first"), ("second", .text "done")]))

-- An else-if subject belongs to its own branch, including any calls in its arguments.
private def guardedCallSubject : String := r#"
platform Console { fn print(value: any): unit }
type Message: string
type Mode: disabled | enabled(text: Message)
type Count: int
op Count: <
type Pair: (first: Message, second: Message)
fn classify(text: Message): Mode { return enabled(text = text) }

entry fn combine(first: Mode, second: Mode): Pair needs { Console } {
  let flag: Count = match first { disabled => 0 enabled => 1 }
  return if flag < 1 {
    (first = "early", second = "early")
  } else if flag < match classify(match second {
    disabled => "skipped"
    enabled => { Console.print(second.text) second.text }
  }) { disabled => 1 enabled => 2 } {
    (first = "later", second = "later")
  } else {
    (first = "fallback", second = "fallback")
  }
}
"#

#guard decide (callTrace guardedCallSubject (.tag "disabled" []) (enabled "second") =
  some ([], .parts [("first", .text "early"), ("second", .text "early")]))

end ButtermilkTest.Match
