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

private def quietHandoff :=
  workflow.replace "  return match output {" "  let carried: State = for item in items with previous = output { previous }\n  return match carried {"
    |>.replace "vacant => output" "vacant => carried"
    |>.replace "output.ticket" "carried.ticket"
    |>.replace "output.audit" "carried.audit"

#guard ids quietHandoff == []
#guard ids (quietHandoff.replace "with previous = output { previous }"
  "with previous = output { ready(ticket = fallback, audit = fallback) }") == ["K5"]

private def writesInLoop :=
  workflow.replace "items: Tickets, fallback:" "items: Tickets, recipients: Tickets, fallback:"
    |>.replace "  return match output {"
      "  let published: State = for recipient in recipients with last = output {\n    match last {"
    |>.replace "vacant => output" "vacant => last"
    |>.replace "output.ticket" "last.ticket"
    |>.replace "output.audit" "last.audit"
    |>.replace "    }\n  }\n}" "    }\n    }\n  }\n  return published\n}"

#guard ids (writesInLoop.replace "onlyRemainingCall" "nextCallOrEnd") == []
#guard ids writesInLoop == ["K5"]

private def callsAfterLoop (source : String) :=
  source.replace "  return published" "  Access.write(fallback)\n  return published"

#guard ids (callsAfterLoop (writesInLoop.replace "onlyRemainingCall" "nextCallOrEnd")) == ["K5"]

private def writesOnce :=
  writesInLoop.replace ", recipients: Tickets" ""
    |>.replace "  let published: State" "  let recipients: Tickets = [fallback]\n  let published: State"

#guard ids writesOnce == []
#guard ids (writesOnce.replace "Access.write(last.ticket)" "Access.write(fallback)") == ["K5"]
#guard ids (writesOnce.replace "[fallback]" "[]") == ["K5"]
#guard ids (writesOnce.replace "[fallback]" "[fallback, fallback]") == ["K5"]
#guard ids (callsAfterLoop writesOnce) == ["K5"]

private def capturesInSecondLoop :=
  workflow.replace "  let output: State = for item in items"
    "  let candidates: Tickets = for item in items with rest = items { rest }\n  let output: State = for item in candidates"

#guard ids capturesInSecondLoop == []

private def capturesInNestedLoop :=
  workflow.replace "for item in items with state = vacant {"
    "for outerItem in items with previous = vacant {\n    for item in items with state = previous {"
    |>.replace "  }\n  return match output" "    }\n  }\n  return match output"

#guard ids capturesInNestedLoop == []

private def rejectsAndStops :=
  workflow.replace
    "onlyRemainingCall(Access.issue) == Access.write(reply.ticket) when reply == granted"
    "remainingCalls(Access.issue) == 0 and result == stopped when reply == denied"
    |>.replace "type State: vacant | ready" "type State: vacant | stopped | ready"
    |>.replace "ready => state" "ready => state\n      stopped => state"
    |>.replace "vacant => output" "vacant => output\n    stopped => output"
    |>.replace "denied => { Access.write(fallback) vacant }" "denied => stopped"
    |>.replace "audit = issued.ticket" "audit = fallback"

#guard ids rejectsAndStops == []
#guard ids (rejectsAndStops.replace "remainingCalls(Access.issue) == 0 and result == stopped"
  "result == stopped and remainingCalls(Access.issue) == 0") == []
#guard ids (rejectsAndStops.replace "result == stopped" "result == vacant") == ["K5"]
#guard ids (rejectsAndStops.replace "result == stopped" "result == ready") == ["K2"]
#guard ids (rejectsAndStops.replace "stopped => output" "stopped => vacant") == ["K5"]
#guard ids (rejectsAndStops.replace "== 0 and result" "== 1 and result") == ["K2"]
#guard ids (rejectsAndStops.replace "stopped => output" "stopped => { Access.write(fallback) output }") == ["K5"]

private def publishWithoutLoop := "
type Publication: published | publishRejected
type Decision: acknowledge | retryPublish
platform Store { fn publish(): Publication }
entry fn run(): Decision needs { Store }
  ensures remainingCalls(Store.publish) == 0 and result == acknowledge when reply == published
  ensures remainingCalls(Store.publish) == 0 and result == retryPublish when reply == publishRejected
{
  let outcome: Publication = Store.publish()
  return match outcome {
    published => acknowledge
    publishRejected => retryPublish
  }
}"

#guard ids publishWithoutLoop == []
#guard ids (publishWithoutLoop.replace "result == retryPublish" "result == acknowledge") == ["K5"]

end ButtermilkTest.ReplyHandoffs
