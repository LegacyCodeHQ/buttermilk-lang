import ButtermilkText.Command

namespace ButtermilkTest.ForFold

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/folds.bm"

#guard (checkCommand "folds.bm" source).exit == 0
#guard (checkCommand "folds.bm" (source.replace "item in input" "item in initial")).exit != 0
#guard (checkCommand "folds.bm" (source.replace "with acc" "with item")).exit != 0

#guard match parseProgram source with
  | .ok file =>
    let records := IR.runTestsIR (IR.lowerSource "folds.bm" file)
    (records.map fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns 4", some "  returns 9", some "  returns -1", some "  returns 0",
       some "  returns 6", some "  returns 0", some "  returns 9223372036854775806"]
  | .error _ => false

#guard match parseProgram source with
  | .ok file =>
    let records := IR.runTestsIR (IR.lowerSource "folds.bm" file)
    (records.lookup "visitsListInOrder").join ==
      some ["test visitsListInOrder", "  trace([3, 1, 2])", "  Console.print(3)",
        "  Console.print(1)", "  Console.print(2)", "  returns 6"] &&
    (records.lookup "skipsEmptyBody").join ==
      some ["test skipsEmptyBody", "  trace([])", "  returns 0"]
  | .error _ => false

end ButtermilkTest.ForFold
