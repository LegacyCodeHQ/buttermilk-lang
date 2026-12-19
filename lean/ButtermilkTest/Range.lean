import ButtermilkText.Command

namespace ButtermilkTest.Range

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/ranges.bm"

#guard (checkCommand "ranges.bm" source).exit == 0
#guard (checkCommand "ranges.bm" (source.replace "0..<2" "2..<0")).stderr.startsWith "error[R2]"
#guard (checkCommand "ranges.bm" (source.replace "range<PageIndex>" "range<PageRange>")).stderr.startsWith "error[R1]"
#guard (checkCommand "ranges.bm" (source.replace "from: PageIndex" "from: Tick")).exit != 0

#guard match parseProgram source with
  | .ok file =>
    let results := IR.runTestsIR (IR.lowerSource "ranges.bm" file)
    (results.map fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns 0", some "  returns (start = -2, end = 2)",
       some "  returns (start = -1, end = -1)", some "  returns 9223372036854775807",
       some "  returns (start = -2, end = 2)"]
  | .error _ => false

#guard match parseProgram source with
  | .ok file =>
    ((IR.runTestsIR (IR.lowerSource "ranges.bm" file)).lookup "evaluatesBoundsOnceInOrder").join ==
      some ["test evaluatesBoundsOnceInOrder", "  tracedPages(-2, 2)", "  Console.print(-2)",
        "  Console.print(2)", "  returns (start = -2, end = 2)"]
  | .error _ => false

#guard let reversed := source.replace "pages(-2, 2)" "pages(2, -2)"
  (checkCommand "ranges.bm" reversed).exit == 0 &&
    (match parseProgram reversed with
      | .ok file =>
        (IR.runTestsIR (IR.lowerSource "ranges.bm" file)).lookup "usesSignedBounds" == some none
      | .error _ => false)

end ButtermilkTest.Range
