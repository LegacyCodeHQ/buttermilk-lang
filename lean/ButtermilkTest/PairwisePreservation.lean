import Buttermilk.PairwisePreservation
import Buttermilk.CompatibilityScan
import ButtermilkTest.Verification

namespace ButtermilkTest.PairwisePreservation

open Buttermilk.PairwisePreservation

private def compatible (a b : Nat × Nat × Nat) : Prop :=
  a.1 ≠ b.1 ∨ a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1

example (before after : List (Nat × Nat × Nat))
    (valid : before.Pairwise compatible) (removed : after.Sublist before) :
    after.Pairwise compatible :=
  remove_preserves valid removed

example (before after : List (Nat × Nat × Nat)) (new : Nat × Nat × Nat)
    (valid : before.Pairwise compatible) (removed : after.Sublist before)
    (available : ∀ existing ∈ after, compatible existing new) :
    (after ++ [new]).Pairwise compatible :=
  append_preserves (remove_preserves valid removed) available

example : compatible (1, 0, 2) (1, 2, 4) := by simp [compatible]
example : ¬ compatible (1, 0, 3) (1, 2, 4) := by simp [compatible]
example : compatible (1, 0, 3) (2, 2, 4) := by simp [compatible]

end ButtermilkTest.PairwisePreservation

namespace ButtermilkTest.PairwisePreservation

open Buttermilk ButtermilkText

private def availabilityFixture :=
  "import std.lists { appendItem } type Minute: int op Minute: < type Window: (start: Minute, end: Minute) " ++
  "type Windows: list<Window> type Availability: free | occupied " ++
  "fn compare(old: Window, new: Window): Availability { " ++
  "return if old.start < new.end and new.start < old.end { occupied } else { free } } " ++
  "fn availability(windows: Windows, request: Window): Availability { " ++
  "return for old in windows with status = free { " ++
  "let result: Availability = compare(old, request) " ++
  "match result { free => status occupied => occupied } } } "

private def scanRecognized (source : String) : Bool :=
  match parseProgram source with
  | .ok file => (file.fnNamed? "availability").any (fun scan => (CompatibilityScan.fromScanner file scan).isSome)
  | .error _ => false

#guard scanRecognized availabilityFixture
#guard !scanRecognized (availabilityFixture.replace "free => status" "free => free")
#guard !scanRecognized (availabilityFixture.replace "compare(old, request)" "compare(request, old)")


private def updates (scanInput keep : String) : String :=
  availabilityFixture.replace "op Minute: <" "op Minute: <, ==" ++
  "fn (items: Windows) append(item: Window): Windows { return appendItem(items, item) } type Audit: clear(previous: Windows) | conflict " ++
  "type Schedule: (confirmed: Windows) " ++
  "fn valid(windows: Windows): Audit { return for window in windows with seen = clear(previous = []) { " ++
    "match seen { clear => { let decision: Availability = availability(seen.previous, window) " ++
      "match decision { free => clear(previous = seen.previous.append(window)) occupied => conflict } " ++
    "} conflict => conflict } } } " ++
  "fn cancel(windows: Windows, start: Minute): Windows " ++
    "ensures valid(result) == clear when valid(windows) == clear " ++
    "{ return for row in windows with kept = [] { if row.start == start { kept } else { " ++ keep ++ " } } } " ++
  "fn append(windows: Windows, proposed: Window): Windows " ++
    "ensures valid(result) == clear when valid(windows) == clear " ++
    "{ let status: Availability = availability(" ++ scanInput ++ ", proposed) " ++
    "return match status { free => windows.append(proposed) occupied => windows } } " ++
  "fn replace(schedule: Schedule, start: Minute, proposed: Window): Schedule " ++
    "ensures valid(result.confirmed) == clear when valid(schedule.confirmed) == clear " ++
    "{ let remaining: Windows = cancel(schedule.confirmed, start) return (confirmed = append(remaining, proposed)) } " ++
  "entry fn run(schedule: Schedule, start: Minute, proposed: Window): Schedule { return replace(schedule, start, proposed) }"

#guard Verification.ids (updates "windows" "kept.append(row)") == []
#guard Verification.ids (updates "[]" "kept.append(row)") == ["K5", "K5"]
#guard Verification.ids (updates "windows" "kept.append(row).append(row)") == ["K5", "K5"]

end ButtermilkTest.PairwisePreservation
