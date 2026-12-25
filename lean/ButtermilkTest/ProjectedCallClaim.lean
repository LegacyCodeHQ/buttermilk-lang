import ButtermilkText

open Buttermilk

private def source (left right : String) := "
import std.lists { appendItem }

type Id: int
type Ids: list<Id>
type State: (kept: Ids, report: Ids)

fn appendAll(before: Ids, after: Ids): Ids {
  return for row in after with ids = before {
    appendItem(ids, row)
  }
}

fn recordChange(before: Ids, after: Ids): State
  ensures result.report == appendAll(before, result.kept)
{
  let kept: Ids = appendAll(after, before)
  return (kept = kept, report = appendAll(" ++ left ++ ", " ++ right ++ "))
}

entry fn run(before: Ids, after: Ids): State {
  return recordChange(before, after)
}
"

private def errors (text : String) : List String :=
  match ButtermilkText.readProgram text [] with
  | .error _ => ["parse"]
  | .ok program => program.errors.map (·.id.code)

#guard errors (source "before" "kept") == []
#guard errors (source "before" "after") == ["K5"]
#guard errors (source "kept" "before") == ["K5"]
