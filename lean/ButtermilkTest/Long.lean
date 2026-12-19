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

end ButtermilkTest.Long
