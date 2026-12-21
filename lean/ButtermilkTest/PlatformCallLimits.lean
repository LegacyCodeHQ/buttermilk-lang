import ButtermilkTest.Verification

namespace ButtermilkTest.PlatformCallLimits

open ButtermilkTest.Verification (ids)

private def reporter := include_str "../../targets/conformance/Reporter/page_retry.bm"

#guard ids reporter == []
#guard ids (reporter.replace "calls(PageRequests.fetchOnce) <= 3" "calls(PageRequests.fetchOnce) <= 2") == ["K5"]
#guard ids (reporter.replace "calls(PageRequests.fetchOnce) <= 3" "calls(PageRequests.fetchOnce) <= 4") == []
#guard ids (reporter.replace "0..<3" "0..<4") == ["K5"]
#guard ids (reporter.replace "calls(PageRequests.fetchOnce)" "calls(PageRequests.missing)") == ["K2"]

private def nested := "
platform Console { fn print(value: any): unit }
type Item: int
type Items: list<Item>
let items: Items = [1, 2]
entry fn run(initial: Item): Item needs { Console }
  ensures calls(Console) <= 7
{
  Console.print(initial)
  let copy: Items = items
  return for item in copy with acc = initial {
    Console.print(item)
    for value in copy with next = acc {
      Console.print(value)
      next
    }
  }
}"

#guard ids nested == []
#guard ids (nested.replace "<= 7" "<= 6") == ["K5"]
#guard ids (nested.replace "[1, 2]" "[]" |>.replace "<= 7" "<= 1") == []
private def dynamic := nested.replace "let items: Items = [1, 2]" ""
  |>.replace "run(initial: Item)" "run(initial: Item, items: Items)"

#guard ids dynamic == ["K5"]

private def setupCalls := "
platform Console { fn print(value: any): unit }
type Item: int
op Item: <=
type Items: list<Item>
entry fn run(initial: Item): Item needs { Console }
  ensures calls(Console.print) <= 3
{
  let items: Items = [if initial <= 0 { Console.print(initial) initial } else { initial }]
  return for item in items with acc = if initial <= 0 {
    Console.print(initial)
    initial
  } else {
    Console.print(initial)
    initial
  } {
    Console.print(item)
    acc
  }
}"

#guard ids setupCalls == []
#guard ids (setupCalls.replace "<= 3" "<= 2") == ["K5"]

private def backfill := include_str "../../targets/conformance/Reporter/backfill_pages.bm"

#guard ids backfill == []
#guard ids (backfill.replace "calls(Backfill.fetchCommitPage)" "calls(Backfill)") == ["K5"]
-- Isolate the budget rule. The extra fetch also affects reply guarantees
-- about the original read stopping the delivery.
private def budgetOnly :=
  String.intercalate "\n" ((backfill.splitOn "\n").filter fun line =>
    !line.startsWith "  ensures " || line.startsWith "  ensures calls(")

#guard ids (budgetOnly.replace "let fetched: PageRead"
  "let _: PageRead = Backfill.fetchCommitPage(lease, checkpoint.next)\n            let fetched: PageRead") == ["K5"]
#guard ids (backfill.replace "int in 0..<2147483648" "int") == ["K2"]
#guard ids (backfill.replace "<= budget" "<= initial") == ["K2"]

end ButtermilkTest.PlatformCallLimits
