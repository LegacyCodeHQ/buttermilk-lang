import Buttermilk.Rebuild
open Buttermilk Buttermilk.IR

private def before : List (String × Result) :=
  [("step", .number 1), ("policy", .number 4)]

#guard replaceField before "step" (.number 2) == [("step", .number 2), ("policy", .number 4)]
#guard replaceField before "other" (.number 2) == before
example (k : String) (h : k ≠ "step") :
    (replaceField before "step" (.number 2)).lookup k = before.lookup k := by
  simp [lookup_replaceField, h]
