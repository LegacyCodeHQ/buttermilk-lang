import ButtermilkTest.Verification

/-! A list fold's guarded numeric payload bound, as in the waitlist model. -/

namespace ButtermilkTest.Verification

/-- A guarded payload can describe the smallest qualifying ticket. -/
private def ticketFold (order fallback : String) : String :=
  "type TicketId: int op TicketId: < type Eligibility: ready | blocked op Eligibility: == " ++
  "type Ticket: (id: TicketId, eligible: Eligibility) type Queue: list<Ticket> " ++
  "type Selection: noTicket | select(id: TicketId) " ++
  "fn choose(queue: Queue): Selection " ++
  "ensures result.id <= t.id for t in queue when result == select and t.eligible == ready " ++
  "{ return for candidate in queue with current = noTicket { " ++
  "if candidate.eligible == ready { match current { " ++
  "noTicket => select(id = candidate.id) " ++
  "select => if " ++ order ++ " { select(id = candidate.id) } else { current } } " ++
  "} else { " ++ fallback ++ " } } } " ++
  "entry fn run(queue: Queue): Selection { return choose(queue) }"

#guard ids (ticketFold "candidate.id < current.id" "current") == []
#guard ids (ticketFold "current.id < candidate.id" "current") == ["K5"]
#guard ids (ticketFold "candidate.id < current.id" "noTicket") == ["K5"]

-- The same rule can preserve the greatest eligible ticket.
#guard ids ((ticketFold "current.id < candidate.id" "current").replace
  "result.id <= t.id" "result.id >= t.id") == []

private def ticketWithPayload (order : String) : String :=
  (ticketFold order "current")
    |>.replace "select(id: TicketId)" "select(eligible: Eligibility, id: TicketId)"
    |>.replace "select(id = candidate.id)" "select(eligible = candidate.eligible, id = candidate.id)"

#guard ids (ticketWithPayload "candidate.id < current.id") == []
#guard ids (ticketWithPayload "current.id < candidate.id") == ["K5"]

private def ticketWithRow (order : String) : String :=
  (ticketFold order "current")
    |>.replace "select(id: TicketId)" "select(picked: Ticket)"
    |>.replace "select(id = candidate.id)" "select(picked = candidate)"
    |>.replace "result.id <= t.id" "result.picked.id <= t.id"

#guard ids (ticketWithRow "candidate.id < current.picked.id") == []
#guard ids (ticketWithRow "current.picked.id < candidate.id") == ["K5"]
#guard ids ((ticketWithRow "current.picked.id < candidate.id").replace
  "result.picked.id <= t.id" "result.picked.id >= t.id") == []

end ButtermilkTest.Verification
