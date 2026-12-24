import ButtermilkText.Command

namespace ButtermilkTest.Double

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/double_values.bm"

#guard (checkCommand "double_values.bm" source).exit == 0
#guard (checkCommand "double_values.bm" (source.replace "double" "int")).stderr.startsWith "error[V5]"
#guard (checkCommand "double_values.bm" (source.replace "36.5" "36")).stderr.startsWith "error[V5]"
#guard let ir := (irCommand "double_values.bm" source).stdout
  ["9223372036854775808", "4591870180066957722", "4591870180066957723"].all (ir.contains ·)

private def lookup : String := include_str "../../targets/conformance/examples/double_lookup.bm"

#guard (checkCommand "double_lookup.bm" lookup).exit == 0
#guard (checkCommand "double_lookup.bm"
  (lookup.replace "  measure(-0.0)" "  Sensor.read(-0.0) returns 0.0\n  measure(-0.0)")).stderr.startsWith "error[X6]"
#guard (checkCommand "double_values.bm" (source.replace "36.5" (String.ofList (List.replicate 310 '9') ++ ".0"))).stderr.startsWith "error[V5]"
#guard (checkCommand "double_values.bm" (source.replace "type Temperature: double" "type Temperature: double\nop Temperature: +")).stderr.startsWith "error[O2]"

end ButtermilkTest.Double
