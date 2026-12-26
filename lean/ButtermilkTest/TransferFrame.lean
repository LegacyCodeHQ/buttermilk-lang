import Buttermilk.TransferFrame

open Buttermilk Buttermilk.Verification

private def key := (⟨"id", ⟨1, 1⟩⟩ : Name)

private def booking (id : Int) (window : String) : Result :=
  .parts [("id", .number id), ("window", .text window)]

private def older : TransferFrame.Entry := ⟨8, booking 8 "60–90"⟩
private def later : TransferFrame.Entry := ⟨2, booking 2 "90–120"⟩
private def untouched : Result := booking 3 "150–180"
private def base : TransferFrame.Lanes :=
  ⟨[booking 7 "0–30"], [older.row, untouched, later.row]⟩

private def afterFirst : TransferFrame.Lanes :=
  ⟨appendItem base.confirmed older.row, TransferFrame.removeKey key base.waiting older.key⟩

private def final : TransferFrame.Lanes :=
  ⟨appendItem afterFirst.confirmed later.row, TransferFrame.removeKey key afterFirst.waiting later.key⟩

private theorem routed : TransferFrame.Frame key base final [older, later] := by
  have first : TransferFrame.Step key base afterFirst (some older) :=
    .transfer (by decide) (by decide)
  have second : TransferFrame.Step key afterFirst final (some later) :=
    .transfer (by decide) (by decide)
  exact ((TransferFrame.Frame.initial key base).advance first).advance second

#guard final.waiting == [untouched]
example : (final.confirmed.drop base.confirmed.length).map (·.project [key]) =
    [some (.number 8), some (.number 2)] := routed.report

example : final.waiting = TransferFrame.removeReported key base.waiting [.number 8, .number 2] :=
  routed.waiting_from_report (by decide)
