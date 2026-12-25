import ButtermilkText.Command

namespace ButtermilkTest.ListCount

open Buttermilk ButtermilkText

private def source := include_str "../../targets/conformance/examples/typed_count.bm"

private def checked (text : String) := checkCommand "coupons.bm" text

#guard (checked source).exit == 0
#guard (checked (source.replace "0..<4" "0..<3")).stderr.startsWith "error[L6]"
#guard (checked (source.replace "0..<4" "1..<4")).stderr.startsWith "error[L6]"
#guard (checked (source.replace "count<TotalCount>" "count<UnknownCount>")).exit != 0
#guard (checked (source.replace "count<TotalCount>" "count<CouponCount>")).exit != 0
#guard (checked (source.replace "{ appendItem, count }" "{ appendItem }")).exit != 0
#guard (checked (source ++ r#"
entry fn unknown(coupons: Coupons): CouponCount {
  return count<CouponCount>(coupons)
}
"#)).exit != 0

#guard match parseProgram source with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "coupons.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns 3", some "  returns 0", some "  returns 1", some "  returns equal"]
  | .error _ => false

private def bounded := include_str "../../targets/conformance/examples/bounded_list_count.bm"

#guard (checked bounded).exit == 0
#guard (checked (bounded.replace "type AnxietyAnswerCount: int in 0..<8"
  "type AnxietyAnswerCount: int in 0..<7")).stderr.startsWith "error[L6]"
#guard (checked (bounded.replace "\"g\"]" "\"g\", \"h\"]")).stderr.startsWith "error[L7]"
#guard (checked (bounded.replace "list<Answer> in 0..<8" "list<Answer> in -1..<8")).stderr.startsWith "error[T12]"
#guard (checked (bounded.replace "list<Answer> in 0..<8" "list<Answer>+ in 0..<1")).stderr.startsWith "error[T12]"
#guard (checked ((bounded.replace "{ count }" "{ appendItem, count }") ++ r#"
entry fn extend(answers: AnxietyAnswers, answer: Answer): AnxietyAnswers {
  return appendItem(answers, answer)
}
"#)).stderr.startsWith "error[L8]"

#guard match parseProgram bounded with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "bounded_list_count.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns 0", some "  returns 7"]
  | .error _ => false

end ButtermilkTest.ListCount
