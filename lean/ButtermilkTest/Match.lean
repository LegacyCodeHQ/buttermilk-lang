import Buttermilk.Match
import Buttermilk.IR
import Buttermilk.TestRun
import Buttermilk.Check
import ButtermilkText.Parse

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

-- A read through the compared arm counts as reading the tagged head part.
#guard match ButtermilkText.parseProgram reporterSource with
  | .ok file => !(check file).any (fun error => error.id == .U3 && error.found == .text "head")
  | .error _ => false

private def armTypeErrors (source : String) : List ErrorId :=
  match ButtermilkText.parseProgram source with
  | .ok file => (check file).map (·.id) |>.filter fun id => id == .O7 || id == .V5
  | .error error => [error.id]

#guard armTypeErrors reporterSource == []
#guard armTypeErrors (reporterSource.replace "inconclusive => unknown"
  "inconclusive => known(sha = comparison.head)") == [.O7]
#guard armTypeErrors (reporterSource.replace "inconclusive => unknown" "inconclusive => 0") == [.V5]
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
    | some { returnValue := .matchValue _ [fallback, compared] _, .. } =>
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
    | [{ returnValue := .matchValue subject [enabled, disabled] _, .. }] =>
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

end ButtermilkTest.Match
