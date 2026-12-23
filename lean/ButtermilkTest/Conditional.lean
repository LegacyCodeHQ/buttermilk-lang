import ButtermilkText.Command
import ButtermilkText.Format
import Buttermilk.Check
import Buttermilk.Verification
import Buttermilk.MatchRun

namespace ButtermilkTest.Conditional

open Buttermilk

private def source : String :=
  "type CommitSha: string\nop CommitSha: ==, !=\n" ++
  "entry fn select(left: CommitSha, right: CommitSha): CommitSha {\n" ++
  "  return if left != right { left } else if right == \"new\" { right } else { left }\n}\n"

#guard ((ButtermilkText.readCst source).toOption.map (·.write)) == some source
#guard match ButtermilkText.parseProgram source with
  | .ok file =>
    match file.fns with
    | [{ returnValue := .ifValue first _ _ _ yes no _, .. }] =>
      first.op == .notEqual && yes.steps.isSome && no.steps.isNone &&
        match no.result with
        | .ifValue second _ _ _ _ alternative _ => second.op == .equal && alternative.steps.isSome
        | _ => false
    | _ => false
  | .error _ => false
#guard (ButtermilkText.parseProgram (source.replace " else { left }" "")).isOk == false

private def diagnostics (text : String) : List ErrorId :=
  match ButtermilkText.parseProgram text with
  | .ok file => (check file).map (·.id)
  | .error error => [error.id]

#guard diagnostics source == []
#guard (diagnostics (source.replace "==, !=" "==")).contains .O4
#guard (diagnostics (source.replace "left != right" "\"old\" != \"new\"")).contains .IF1
#guard (diagnostics (source.replace "{ right } else" "{ 42 } else")).contains .V5
#guard (diagnostics (source.replace "right: CommitSha" "right: BranchRef" |> ("type BranchRef: string\n" ++ ·))).contains .O9

private def selected (left right : String) : Option Result := do
  let file ← (ButtermilkText.parseProgram
    (source.replace "{ right } else { left }" "{ let local: CommitSha = right local } else { \"fallback\" }")).toOption
  let fn ← file.fns.head?
  evalSourceValue file true 64 [("left", .text left), ("right", .text right)] fn.returnValue fn.result.text

#guard match selected "first" "First", selected "new" "new", selected "old" "old" with
  | some (.text "first"), some (.text "new"), some (.text "fallback") => true
  | _, _, _ => false

private def contractSource : String :=
  "type CommitSha: string\nop CommitSha: ==\ntype Amount: int\n" ++
  "fn positive(value: Amount): Amount requires value > 0 { return value }\n" ++
  "entry fn amount(left: CommitSha, right: CommitSha): Amount {\n" ++
  "  return positive(if left == right { let amount: Amount = 2 amount } else { 1 })\n}\n"

private def contractErrors (text : String) : List ErrorId :=
  match ButtermilkText.parseProgram text with
  | .ok file => (verify file).map (·.id)
  | .error error => [error.id]

#guard contractErrors contractSource == []
#guard contractErrors (contractSource.replace "else { 1 }" "else { 0 }") == [.K4]

private def tracePosition : Position := ⟨1, 1⟩

private def traceBranch (operation : String) (result : Value) : ConditionalBranch Value :=
  ⟨some [.call ⟨"Console", tracePosition⟩ ⟨operation, tracePosition⟩ []], result⟩

private def traceOperand (operation text : String) : Value :=
  let position := tracePosition
  .ifValue { op := .equal, position := position } (.text "same" position) (.text "same" position) "Message"
    (traceBranch operation (.text text position)) (traceBranch "skipped" (.text "unused" position)) position

private theorem traceOperand_runs (operation text : String) :
    Source.RunValue { decls := [] } [] 0 [] (traceOperand operation text) "Message"
      [⟨"Console", operation, []⟩] (.text text) := by
  unfold traceOperand
  exact .ifValue .text .text (.call .nil (.ret .text))

-- Both operands complete, in order, before the chosen branch makes its call.
example : Source.RunValue { decls := [] } [] 0 []
    (.ifValue { op := .notEqual, position := tracePosition } (traceOperand "first" "x") (traceOperand "second" "y") "Message"
      (traceBranch "chosen" (.text "result" tracePosition)) (traceBranch "skipped" (.text "other" tracePosition)) tracePosition)
    "Message" [⟨"Console", "first", []⟩, ⟨"Console", "second", []⟩, ⟨"Console", "chosen", []⟩] (.text "result") :=
  .ifValue (traceOperand_runs "first" "x") (traceOperand_runs "second" "y") (.call .nil (.ret .text))

#guard (ButtermilkText.checkCommand "conditional.bm" source).exit == 0
#guard (ButtermilkText.irCommand "conditional.bm" source).exit == 0
#guard (ButtermilkText.irCommand "conditional.bm"
  (contractSource.replace "else { 1 }" "else { 0 }")).stderr.startsWith "error[K4]"

private def formatted : String :=
  "type CommitSha: string\nop CommitSha: ==, !=\n\n" ++
  "entry fn select(left: CommitSha, right: CommitSha): CommitSha {\n" ++
  "  return if left != right {\n    left\n  } else if right == \"new\" {\n    right\n  } else {\n    left\n  }\n}\n"

#guard (ButtermilkText.format source).toOption == some formatted
#guard (ButtermilkText.format formatted).toOption == some formatted

private def effectSource : String := include_str "../../targets/conformance/examples/conditional.bm"

#guard match ButtermilkText.parseProgram effectSource with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "conditional.bm" file)).map Prod.snd == [
      some ["test evaluatesLeftThenRightThenSelected", "  order(\"a\", \"b\")", "  Console.print(\"a\")", "  Console.print(\"b\")",
        "  Console.print(\"different\")", "  returns [\"different\", \"changed\"]"],
      some ["test skipsUnselectedEffects", "  order(\"c\", \"c\")", "  returns [\"c\", \"same\"]"]]
  | .error _ => false

#guard (diagnostics (effectSource.replace "entry fn order" "fn order" |>.replace " needs { Console }" "")).contains .M6

private def ordering : String := include_str "../../targets/conformance/Reporter/complete_refresh.bm"

#guard (ButtermilkText.checkCommand "complete_refresh.bm" ordering).exit == 0
#guard (diagnostics (ordering.replace "<, <=, >, >=" "<=, >, >=")).contains .O4
#guard (diagnostics (ordering.replace "RefreshRequest: int" "RefreshRequest: string")).contains .IF1
#guard (diagnostics (ordering.replace "RefreshRequest: int" "RefreshRequest: string")).contains .O2

#guard match ButtermilkText.readCst ordering with
  | .ok cst => cst.write == ordering
  | .error _ => false

#guard (ButtermilkText.format (ordering.replace "completed < finished" "completed<finished"
  |>.replace "finished <= requested" "finished< =requested")).toOption == some ordering

#guard match ButtermilkText.parseProgram ordering with
  | .ok file =>
    let results := (IR.runTestsIR (IR.lowerSource "complete_refresh.bm" file)).map fun (_, trace) =>
      trace.bind List.getLast?
    results == (["5", "3", "8", "3", "-1", "8", "3", "3"].map fun n => some ("  returns " ++ n))
  | .error _ => false

end ButtermilkTest.Conditional
