import ButtermilkText.Command

namespace ButtermilkTest.ListAppend

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/list_append.bm"

#guard (checkCommand "list_append.bm" source).exit == 0
#guard (checkCommand "list_append.bm" (source.replace "op Items: append" "")).exit != 0
#guard (checkCommand "list_append.bm" (source.replace "empty.append(1)" "empty.append()")).exit != 0
#guard (checkCommand "list_append.bm" (source.replace "empty.append(1)" "empty.append(\"x\")")).exit != 0
#guard (checkCommand "list_append.bm"
  (source.replace "type Items: list<Item>" "type Other: int\nlet other: Other = 1\ntype Items: list<Item>"
    |>.replace "empty.append(1)" "empty.append(other)")).stderr.startsWith "error[O9]"
#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "list_append.bm" file)
    traces.map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns [1, 2, 3]", some "  returns [2, 3]", some "  returns 2", some "  returns [1, 2, 3, 5]"]
  | .error _ => false

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "list_append.bm" file)
    (traces.lookup "appendsWithoutChangingEarlierLists").join ==
      some ["test appendsWithoutChangingEarlierLists", "  keepBothCopies([1])",
        "  Console.print([1, 2, 3])", "  Console.print([1, 2, 3, 4])", "  returns [1, 2, 3, 5]"]
  | .error _ => false

end ButtermilkTest.ListAppend
