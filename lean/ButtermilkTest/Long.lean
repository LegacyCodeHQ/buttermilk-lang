import ButtermilkText.Command

namespace ButtermilkTest.Long

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/long_values.bm"

#guard (checkCommand "long_values.bm" source).exit == 0
#guard (checkCommand "long_values.bm" (source.replace "9223372036854775807" "9223372036854775808")).stderr.startsWith "error[V5]"
#guard (checkCommand "long_values.bm" (source.replace "-9223372036854775808" "-9223372036854775809")).stderr.startsWith "error[V5]"

#guard let outcome := irCommand "long_values.bm" source
  outcome.exit == 0 && (outcome.stdout.splitOn "\"9223372036854775807\"").length == 2 &&
    (outcome.stdout.splitOn "\"-9223372036854775808\"").length == 2

private def deadline : String := include_str "../../targets/conformance/Reporter/retry_deadline.bm"

#guard (checkCommand "retry_deadline.bm" deadline).exit == 0
#guard (checkCommand "retry_deadline.bm"
  (deadline.replace "requires now <= 9223372036854775777" "requires now <= 9223372036854775778")).stderr.startsWith "error[K6]"
#guard (checkCommand "retry_deadline.bm"
  (deadline.replace "ensures result - 30 == now" "ensures result - 29 == now")).stderr.startsWith "error[K5]"

#guard match parseProgram deadline with
  | .ok file =>
    let results := IR.runTestsIR (IR.lowerSource "retry_deadline.bm" file)
    (results.map fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns 130", some "  returns 9223372036854775807", some "  returns -9223372036854775808"]
  | .error _ => false

end ButtermilkTest.Long
