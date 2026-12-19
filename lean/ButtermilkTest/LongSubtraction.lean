import ButtermilkText.Command

namespace ButtermilkTest.LongSubtraction

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/long_subtraction.bm"

#guard (checkCommand "long_subtraction.bm" source).exit == 0
#guard (checkCommand "long_subtraction.bm" (source.replace "op LongCount: -" "")).stderr.startsWith "error[O4]"

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "long_subtraction.bm" file)
    ((traces.lookup "subtractsLongValues").join.bind List.getLast?) == some "  returns 1" &&
    ((traces.lookup "wrapsLongSubtraction").join.bind List.getLast?) == some "  returns 9223372036854775807"
  | .error _ => false

end ButtermilkTest.LongSubtraction
