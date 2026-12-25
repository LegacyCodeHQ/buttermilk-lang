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

private def guarded := include_str "../../targets/conformance/examples/guarded_list_append.bm"

#guard (checked guarded).exit == 0
#guard (checked ((guarded.replace "op AnswerCount: <" "op AnswerCount: <=").replace
  "< 7 {" "<= 7 {")).stderr.startsWith "error[L8]"
#guard (checked ((guarded.replace
  "entry fn recordAnswer(answers: AnxietyAnswers, answer: Answer)"
  "entry fn recordAnswer(checked: AnxietyAnswers, answers: AnxietyAnswers, answer: Answer)").replace
  "count<AnswerCount>(answers)" "count<AnswerCount>(checked)")).stderr.startsWith "error[L8]"
#guard (checked (((guarded.replace "op AnswerCount: <" "op AnswerCount: >=").replace
  "return if count<AnswerCount>(answers) < 7 {"
  "return if count<AnswerCount>(answers) >= 7 {").replace
  "answerRecorded(answers = appendItem(answers, answer))\n  } else {\n    allQuestionsAnswered"
  "allQuestionsAnswered\n  } else {\n    answerRecorded(answers = appendItem(answers, answer))")).exit == 0

#guard match parseProgram guarded with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "guarded_list_append.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns answerRecorded(answers = [\"a\", \"b\", \"c\", \"d\", \"e\", \"f\", \"g\"])",
       some "  returns allQuestionsAnswered"]
  | .error _ => false

private def nonempty := include_str "../../targets/conformance/examples/nonempty_list.bm"

#guard (checked nonempty).exit == 0
#guard (checked ((nonempty.replace "classify(downloads: Downloads)"
  "classify(observed: Downloads, downloads: Downloads)").replace
  "for copy in downloads" "for copy in observed")).stderr.startsWith "error[L10]"
#guard (checked (nonempty.replace "for copy in downloads with result = noCopies {\n    keptCopies(items = NonEmptyDownloads(downloads))\n  }"
  "keptCopies(items = NonEmptyDownloads(downloads))")).stderr.startsWith "error[L10]"
#guard (checked (nonempty.replace "type NonEmptyDownloads: list<Copy>+"
  "type NonEmptyDownloads: list<Copy>+ in 0..<3")).stderr.startsWith "error[L10]"

#guard match parseProgram nonempty with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "nonempty_list.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns noCopies", some "  returns keptCopies(items = [\"breath\", \"sleep\"])"]
  | .error _ => false

private def emptyGuard := include_str "../../targets/conformance/examples/list_empty_guard.bm"

#guard (checked emptyGuard).exit == 0
#guard (checked (emptyGuard.replace "op Downloads: ==" "")).stderr.startsWith "error[O4]"
#guard (checked (emptyGuard.replace "downloads == []" "downloads == downloads")).stderr.startsWith "error[IF1]"
#guard (checked (emptyGuard.replace "downloads == []" "downloads == [\"extra\"]")).stderr.startsWith "error[IF1]"
#guard (checked ((emptyGuard.replace "classify(downloads: Downloads)"
  "classify(observed: Downloads, downloads: Downloads)").replace
  "if downloads == []" "if observed == []")).stderr.startsWith "error[L10]"
#guard (checked (emptyGuard.replace "noCopies\n  } else {\n    keptCopies(items = NonEmptyDownloads(downloads))"
  "keptCopies(items = NonEmptyDownloads(downloads))\n  } else {\n    noCopies")).stderr.startsWith "error[L10]"

#guard match parseProgram emptyGuard with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "list_empty_guard.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns noCopies", some "  returns keptCopies(items = [\"breath\", \"sleep\"])"]
  | .error _ => false

end ButtermilkTest.ListCount
