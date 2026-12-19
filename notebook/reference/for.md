# Iteration with an accumulator

A `for` expression walks a value of a named list or range type and produces a value.

```bm
type PageIndex: int
type PageRange: range<PageIndex>
type PageCount: int
op PageCount: +

fn countPages(pages: PageRange, initial: PageCount): PageCount {
  return for page in pages with count = initial {
    count + 1
  }
}
```

- **FO0**. A `for` expression can appear inside a function body.
- **FO1**. The collection has a named list or range type. A list visits its
  elements in order. A range visits the integers from its inclusive start to
  its exclusive end in ascending order. The item binding has the declared
  element or endpoint type.
- **FO2**. The item and accumulator have distinct names. The initial expression and the final expression of the body have the
  loop's result type. Evaluate the collection and then the initial expression
  once, before the first iteration.
- **FO3**. The item and accumulator are fresh immutable bindings on each
  iteration. The first iteration gets the initial value. Each subsequent
  iteration gets the previous iteration's result. An empty collection yields
  the initial value. The loop's result is the final accumulator.
- **FO4**. A body can have local steps. Platform calls follow the surrounding
  function's rules. The item and accumulator are in scope only in the body.

A plain effect-only `for` and early exit are deferred until a port needs them.


## Reporter backfill

`targets/conformance/Reporter/backfill_pages.bm` ports the bounded page loop
from Reporter's first-backfill runner, beginning with an already acquired lease.
Pass a budget of 25 to match Reporter's delivery limit. The adapter supplies an
opaque snapshot for each lease and returns a new lease whenever a save or restart
succeeds. The next fetch uses that new lease and the URL in its checkpoint.

A terminal result stays in the accumulator for the remaining slots. A stopped
read or rejected save or restart therefore makes no further platform calls.
A lease that is ready to publish is published after the fold. The adapter boundary
includes the read policy and guarded writes. Acquiring the initial lease,
authentication, logging, and thrown infrastructure errors stay in the host.

The optional comparison uses the actual Reporter TypeScript runner and the
generated Buttermilk TypeScript for the same scenarios. It checks the operation
order, guard revisions, last saved checkpoint, and delivery disposition.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/backfill_pages.bm > /tmp/backfill_pages.json
node targets/typescript/buttermilk-ts.ts /tmp/backfill_pages.json /tmp/backfill_pages
node targets/conformance/Reporter/compare-reporter-backfill.mjs \
  ../legacy-code/apps/reporter /tmp/backfill_pages/generated/backfill_pages.ts
```


### Fetching a page with retries

`fetchPageWithRetry` in `targets/conformance/Reporter/page_retry.bm` uses the
same `pageFailure` function as the standalone retry policy. Each call starts
with the page URL, the delivery's slot, and a starting time. Before each fetch,
including after a wait, the entry checks installation access and then renews
the current lease. A blocked installation skips renewal and fetch. A rejected
renewal skips fetch. Each stop keeps its own result tag. The platform supplies
the observation time on a transient failure.
The timer waits until the calculated deadline. Fetches use the same URL, and
the wait contract is expected to finish at or after its deadline. The next
attempt uses the next zero-based attempt index so the conformance tests can
give separate answers for the same URL.

The fold allows three fetches. A transient failure on the first or second
fetch schedules a wait. A third transient failure ends the run, as do a
successful page, a missing tip, a stopped read, or an unrepresentable
deadline. Remaining slots make no calls after the outcome is known.
Authentication recovery and rate limiting stay in the host adapter.

To exercise both ported entry points together, generate `page_retry.bm` and
pass the resulting TypeScript as the comparison command's third argument.
The mock backfill adapter calls `fetchPageWithRetry` on its fetch boundary.
The comparison checks the access, renewal, fetch, and wait order. If access
becomes blocked or renewal is rejected after a wait, the saved checkpoint
still points to the page that failed.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/page_retry.bm > /tmp/page_retry.json
node targets/typescript/buttermilk-ts.ts /tmp/page_retry.json /tmp/page_retry
node targets/conformance/Reporter/compare-reporter-backfill.mjs \
  ../legacy-code/apps/reporter /tmp/backfill_pages/generated/backfill_pages.ts \
  /tmp/page_retry/generated/page_retry.ts
```
