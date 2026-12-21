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
      [some "  returns 4", some "  returns 9", some "  returns -1", some "  returns 16",
       some "  returns 12", some "  returns 7", some "  returns 6", some "  returns 0",
       some "  returns 9223372036854775806", some "  returns 7", some "  returns 17", some "  returns 7"]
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

#guard match parseProgram source with
  | .ok file =>
    let records := IR.runTestsIR (IR.lowerSource "folds.bm" file)
    (records.lookup "visitsThreeItems").join ==
      some ["test visitsThreeItems", "  traceRange((start = 2, end = 5), 7)",
        "  Console.print(2)", "  Console.print(3)", "  Console.print(4)", "  returns 16"] &&
    (records.lookup "stopsBeforeEnd").join ==
      some ["test stopsBeforeEnd", "  traceRange((start = 2, end = 4), 7)",
        "  Console.print(2)", "  Console.print(3)", "  returns 12"] &&
    (records.lookup "emptyRange").join ==
      some ["test emptyRange", "  traceRange((start = 2, end = 2), 7)", "  returns 7"] &&
    (records.lookup "carriesPlatformResult").join ==
      some ["test carriesPlatformResult", "  advanceRange((start = 2, end = 4), 7)",
        "  Counter.advance(7, 2)", "  Counter.advance(11, 3)", "  returns 17"] &&
    (records.lookup "skipsPlatformCallOnEmptyRange").join ==
      some ["test skipsPlatformCallOnEmptyRange", "  advanceRange((start = 2, end = 2), 7)", "  returns 7"]
  | .error _ => false

end ButtermilkTest.ForFold
