import ButtermilkTest.Verification

namespace ButtermilkTest.ReplyHandoffs

open ButtermilkTest.Verification (ids)

private def workflow := "
type Ticket: string
type Tickets: list<Ticket>
type Issued: granted(ticket: Ticket) | denied
type State: vacant | ready(ticket: Ticket, audit: Ticket)

platform Access {
  fn issue(candidate: Ticket): Issued
  fn write(ticket: Ticket): unit
}

entry fn run(items: Tickets, fallback: Ticket): State needs { Access }
  ensures onlyRemainingCall(Access.issue) == Access.write(reply.ticket) when reply == granted
{
  let output: State = for item in items with state = vacant {
    match state {
      ready => state
      vacant => {
        let issued: Issued = Access.issue(item)
        match issued {
          granted => ready(ticket = issued.ticket, audit = issued.ticket)
          denied => { Access.write(fallback) vacant }
        }
      }
    }
  }
  return match output {
    vacant => output
    ready => {
      Access.write(output.ticket)
      ready(ticket = output.ticket, audit = output.audit)
    }
  }
}"

#guard ids workflow == []
#guard ids (workflow.replace "ticket = issued.ticket, audit" "ticket = item, audit") == ["K5"]
#guard ids (workflow.replace "when reply == granted" "when reply == denied") == ["K2"]

private def writesTwice :=
  workflow.replace "Access.write(output.ticket)" "Access.write(output.ticket)\n      Access.write(output.ticket)"

#guard ids writesTwice == ["K5"]
#guard ids (writesTwice.replace "onlyRemainingCall" "nextCallOrEnd") == []

private def endsAfterSave := workflow.replace "Access.write(output.ticket)" ""

#guard ids endsAfterSave == ["K5"]
#guard ids (endsAfterSave.replace "onlyRemainingCall" "nextCallOrEnd") == []

end ButtermilkTest.ReplyHandoffs
