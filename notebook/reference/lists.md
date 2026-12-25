# Lists

**Status:** Decided

## The problem

A program launched from a console receives its arguments, any number of texts.
Buttermilk has no type for "any number of values", so `main` cannot take them.

## How proof languages model lists

| Language | List | One or more |
| --- | --- | --- |
| Lean | `List α`, inductive: `nil` or `cons head tail` | A subtype, `{ xs : List α // xs ≠ [] }` |
| Dafny | `seq<T>`, a built-in immutable sequence with a length | A subset type, `s: seq<T> \| \|s\| > 0` |
| Coq | `list A`, inductive | `{ l : list A \| l <> nil }` |
| F\*, Liquid Haskell | An inductive list | A refinement, `{v:[a] \| len v > 0}` |
| Agda, Haskell | `List`, `[a]` | A separate type: a head and a tail list |

One base list type, and "one or more" a restriction on it, not a second kind of
list. Buttermilk follows Dafny: a sequence, which every target has as an array.

## Decided

- **A list holds zero or more values of one type, in order, and never changes.**
- **Through a declared type only**, as every primitive is: a list of names means
  something in the domain, so it has a name.

  ```bm
  type Names: list<Name>
  type Arguments: list<Text>+
  ```

  `list` is lowercase, as `int` and `string` are. `+` after the type means one or
  more, as in a regular expression; without it, the list may be empty. Only the
  built-in `list` takes a type; programs do not declare generic types.
- **A list is written in brackets**, each item fitting the item type; `[]` is the
  empty list, an error for a one-or-more list:

  ```bm
  let names: Names = ["Ada", "Bo"]
  let none: Names = []
  let args: Arguments = ["build"]
  ```

- **A list type may grant `first`** on its `op` line. It is available only for a
  one-or-more list. Reading it without a grant is O4, and an unused grant is U5.

  ```bm
  op Arguments: first
  ```

## Length ranges

A list declaration can give its length a half-open range. For example,
`type AnxietyAnswers: list<Answer> in 0..<8` admits zero through seven items.
The endpoints are nonnegative integers. An explicit `+` also requires at least
one item. The two restrictions must admit at least one common length.

A literal must fit the range of its list type. Values received at a platform
boundary must meet the same range before the program uses them. This also
applies to a bounded list carried by a record or a choice.

An append to a bounded list must establish that adding one item still fits its
length range. A comparison between a typed count and an integer literal can
establish this inside the corresponding branch. The count and the append must
read the same immutable list path. A bound for another list, or a bound for a
previous binding of the same name, gives no evidence about this one.

## Using a list as nonempty

In the body of a `for` over a named list path, the current item proves that
that list is nonempty. The proof applies only inside the body, to the same
immutable path. It does not apply to a different list or a new binding.

Use an explicit conversion such as `NonEmptyDownloads(remaining)` to give the
original list its nonempty type. Both types must declare the same item type.
Any length range on the result must hold for all lengths the original list can
have after excluding zero. The conversion preserves the original items and order.

## Checking for an empty list

A named list type can grant `==` on its `op` line. In an `if`, that grant
permits comparing an immutable list path with `[]`. The condition reads the
list once and selects the first branch exactly when the list has no items.
This check does not require a length bound or a count type. The grant does not
permit comparing two lists or comparing a list with a nonempty literal.

Inside `else`, the same immutable path is known to be nonempty. An explicit
conversion can use that fact under the same item and length rules as for an
iteration witness. The fact ends with the branch or when its root is shadowed.

## Counting into a named type

Import `count` from `std.lists` and give the call a declared result type.
List values have no `count` member.
The argument supplies the named list type and its element type. The result type
must be stored as `int` or `long`, and the checker must establish that it
admits the number of items. This applies both to the integer storage limits
and to a range written on the result type.

The checker can establish the length of a written list, an immutable local
bound to a list of known length, and an append to a list of known length.
A bounded list parameter supplies the full interval of possible lengths. The
result type must hold every length in that interval. A list parameter without
an upper bound still needs separate evidence about its length.

```bm
import std.lists { count }

type Coupon: string
type Coupons: list<Coupon>
type CouponCount: int in 0..<4

entry fn example(coupon: Coupon): CouponCount {
  let coupons: Coupons = [coupon]
  return count<CouponCount>(coupons)
}
```

The call evaluates its list expression once. It returns the actual number of
items in the declared result type.

## Adding one item

Import `appendItem` from `std.lists` to append one item to a named list.
The first argument supplies the list type, and the second must fit its item type.
The result has the first argument's named type, keeps the existing items in order,
and adds the new item at the end. An empty input yields one item, and a nonempty
list still yields its own nonempty type.

```bm
import std.lists { appendItem }

type Commit: string
type Commits: list<Commit>

fn (commits: Commits) append(commit: Commit): Commits {
  return appendItem(commits, commit)
}

entry fn copyCommits(source: Commits): Commits {
  return for commit in source with result = [] {
    result.append(commit)
  }
}
```

The two arguments are evaluated once, in order. Append is pure, so the original
list remains available. The named method declares which operation the domain
offers. A method that only forwards its receiver and item to the primitive,
without steps or contracts, has the primitive's append behavior in the verifier.
The former `op Commits: append` grant is rejected.

A bounded list uses the same call inside a branch with room. The domain function
chooses what to return when the list is full.

```bm
import std.lists { appendItem, count }

type Answer: string
type AnxietyAnswers: list<Answer> in 0..<8
type AnswerCount: int in 0..<8
op AnswerCount: <

type AnswerOutcome: answerRecorded(answers: AnxietyAnswers) | allQuestionsAnswered

entry fn recordAnswer(answers: AnxietyAnswers, answer: Answer): AnswerOutcome {
  return if count<AnswerCount>(answers) < 7 {
    answerRecorded(answers = appendItem(answers, answer))
  } else {
    allQuestionsAnswered
  }
}
```

## Removing items by a predicate

A domain exposes removal through a function on its named list type. Inside that
function, an imported `removeOne` or `removeAll` operates on the receiver and
takes a pure predicate. Each call supplies exactly one `noMatch` arm and one
`matched(remaining)` arm. The latter binds the remaining list at its original
named type. Each arm produces the result in the surrounding expression's
expected type, so a method can return a domain choice.

```bm
import std.lists { removeOne }

type Deck: string
op Deck: ==

type Decks: list<Deck>
type DeckRemoval: deckNotDownloaded | deckRemoved(remaining: Decks)

fn (decks: Decks) removeCopy(requested: Deck): DeckRemoval {
  return removeOne(decks, fn (deck: Deck) {
    deck == requested
  }) {
    noMatch => deckNotDownloaded
    matched(remaining) => deckRemoved(remaining = remaining)
  }
}

entry fn deleteDeck(decks: Decks, requested: Deck): DeckRemoval {
  return decks.removeCopy(requested)
}
```

The receiver must be a list that can be empty. The predicate's parameter type
matches the item type and its body can read values already in scope.
`removeOne` removes the first matching item. `removeAll` removes every matching
item. Both keep the remaining items in input order. Exactly one outcome arm
runs, including when `removeAll` matches several items. An empty input selects
`noMatch`. The receiver remains available in either arm.

## A predicate parameter on a domain method

A named predicate type declares the input type of a test. A domain method can
take a value of that type and use it as the predicate in its removal expression.
A lambda captures the immutable values it reads where it is written. Binding
the lambda with `let` preserves those captures.

## The standard library

`appendItem`, `removeOne`, `removeAll`, and `count` are supplied by the compiler
through `std.lists`.

- **Shown as written**, by the reference and by each target's own `show`, never a
  language's printing: `Console.print(["Ada", "Bo"])`, `Console.print([])`.
- **In the targets**, a list type is its language's list, unchangeable where it can
  be; `+` is Buttermilk's to check, not the targets':

  | | `type Names: list<Name>` | `["Ada", "Bo"]` |
  | --- | --- | --- |
  | TypeScript | `readonly Name[]`, branded | `["Ada" as Name, "Bo" as Name] as Names` |
  | Go | `type Names []Name` | `Names{"Ada", "Bo"}` |
  | Java | `record Names(java.util.List<Name> value)` | `new Names(java.util.List.of(…))` |

## `main`'s arguments

`main` declares only what it uses ([`main`](./effects#main)): a program that wants
its arguments models them as its own type, usually a list, and takes it.

## Rules

| ID | Rule |
| -- | ---- |
| L1 | A list's items are of a declared type: `list<Name>`, not `list<string>` |
| L2 | A one-or-more list, `list<Name>+`, is never empty |
| L3 | Only a list is written in brackets |
| L4 | `first` is granted only to a one-or-more list |
| L6 | `count<Result>(items)` requires a declared integer type that holds the established list length |
| L7 | A list literal must fit the declared length range |
| L8 | An append to a bounded list requires evidence of room for one more item |
| L10 | A nonempty conversion must have an iteration witness and preserve the list’s restrictions |
| P29 | `,` or `]` after a list's item |
| P30 | A list type is written `list<Name>`, or `list<Name>+` |

## Going over every item

A [`for` expression](./for) walks a list's items in order, carrying a value
from one to the next. Lists stay built in: defining them in Buttermilk was
dropped ([Imports and the standard library](./imports)).

## Reporter commit deduplication

`targets/conformance/Reporter/deduplicate_commits.bm` ports the deduplication
step in Reporter's `finishImport`. The example takes the commits to merge.
It keeps one copy of each SHA and rejects a SHA with inconsistent timestamps.
On success it returns commits in first-appearance order. Reporter applies its
date filter and SHA sort after deduplication.

A pure fold can look up a commit in the list already accepted. Text equality
compares the SHAs. Two ordered comparisons distinguish equal timestamps from
a conflict. A lookup scans the accepted list, so this version can do quadratic
work. A map would support direct lookup for larger histories.

The deduplication fold uses `result.commits.append(commit)` when it accepts a
new SHA. It uses the existing list when a repeated SHA has the same timestamp.
Both lookup and append are pure, so the example can run without a collection
adapter.

The optional comparison uses the generated TypeScript and Reporter's actual
`finishImport`. It covers every list of up to four commits drawn from three
SHAs and two timestamps. It compares the deduplicated rows before date
filtering and checks that Reporter keeps the previous history on conflict.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/deduplicate_commits.bm > /tmp/deduplicate_commits.json
node targets/typescript/buttermilk-ts.ts /tmp/deduplicate_commits.json /tmp/deduplicate_commits
node targets/conformance/Reporter/compare-reporter-deduplication.mjs \
  ../legacy-code/apps/reporter /tmp/deduplicate_commits/generated/deduplicate_commits.ts
```

## Reporter SHA ordering

`targets/conformance/Reporter/sort_commits.bm` inserts each commit at its
place in the sorted prefix. The outer fold visits the input. The inner fold
walks the prefix and builds a new list with append. Once the new commit is
inserted, the rest of the prefix is copied without further comparisons.
Equal keys keep their input order.

The missing operation is a strict ordering test for strings. The example asks
`ShaOrdering.compare` whether the incoming SHA comes before the existing SHA.
The comparison adapter implements Reporter's lexicographic order on lowercase
hexadecimal SHAs. A strict string `<` would supply the whole comparison needed
here. The example uses insertion sort to test the operations; it rebuilds
lists during insertion.

The optional comparison checks the generated TypeScript against Reporter's
actual `finishImport` on every ordering of up to five distinct SHAs from a
fixed set. The set includes a pair whose first differing character is the last
one. The comparison checks the exact row order, including each row's timestamp.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/sort_commits.bm > /tmp/sort_commits.json
node targets/typescript/buttermilk-ts.ts /tmp/sort_commits.json /tmp/sort_commits
node targets/conformance/Reporter/compare-reporter-sha-sort.mjs \
  ../legacy-code/apps/reporter /tmp/sort_commits/generated/sort_commits.ts
```

## Reporter history cutoff

`targets/conformance/Reporter/filter_commit_history.bm` ports the date filter
in Reporter's `finishImport`. Full history keeps every commit. A configured UTC
start day keeps commits on or after that day. The filter preserves the input
order.

The filter takes the commit timestamps in Unix seconds and calls
`committedAt.utcDay()` when there is a configured cutoff. The comparison script
checks the retained commits against Reporter's publication and checks the order
against the original input. Cases include empty histories, full history,
and commits immediately before, exactly at, and immediately after midnight.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/filter_commit_history.bm > /tmp/filter_commit_history.json
node targets/typescript/buttermilk-ts.ts /tmp/filter_commit_history.json /tmp/filter_commit_history
node targets/conformance/Reporter/compare-reporter-history-cutoff.mjs \
  ../legacy-code/apps/reporter /tmp/filter_commit_history/generated/filter_commit_history.ts
```

## Reporter publication

`targets/conformance/Reporter/finish_import.bm` selects what to publish. Keep
the previous history while pages remain or when the previous publication's
cutoff is at least as recent as the checkpoint's cutoff. An incremental
import also needs a previous publication with the same tip and cutoff as its
recorded base. A replacement considers only the staged commits. An incremental
import considers the previous commits followed by the staged commits.

Once a candidate is ready, deduplicate first. Conflicting timestamps keep
the previous publication, even when the history cutoff would discard the
conflicting commits. Then apply the history cutoff and sort by SHA before
publishing the new history. The pure functions select, deduplicate, and filter
the candidate. The entry point asks `HistoryOrdering` to sort only a candidate
that can be published.

The TypeScript comparison uses the existing Buttermilk SHA sort as its
`HistoryOrdering` adapter and checks the final publication against Reporter's
`finishImport`.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/finish_import.bm > /tmp/finish_import.json
node targets/typescript/buttermilk-ts.ts /tmp/finish_import.json /tmp/finish_import
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/sort_commits.bm > /tmp/sort_commits.json
node targets/typescript/buttermilk-ts.ts /tmp/sort_commits.json /tmp/sort_commits
node targets/conformance/Reporter/compare-reporter-publication.mjs \
  ../legacy-code/apps/reporter /tmp/finish_import/generated/finish_import.ts \
  /tmp/sort_commits/generated/sort_commits.ts
```

## Reporter activity window

`targets/conformance/Reporter/activity_days.bm` builds the zero-filled
30-day window returned by Reporter's `activityDays`. The timestamp determines
the current UTC day. The first day is 29 days earlier, and the exclusive end
is the following day. The range visits each day in ascending order, and the
fold appends a row with a count of zero. Unix timestamps near the epoch can
produce rows for days before the epoch.

The TypeScript comparison checks every day and count against Reporter, including
the epoch, UTC midnight boundaries, a leap day, and Reporter's largest accepted
timestamp.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/activity_days.bm > /tmp/activity_days.json
node targets/typescript/buttermilk-ts.ts /tmp/activity_days.json /tmp/activity_days
node targets/conformance/Reporter/compare-reporter-activity-days.mjs \
  ../legacy-code/apps/reporter /tmp/activity_days/generated/activity_days.ts
```

## Reporter daily commit counts

`targets/conformance/Reporter/read_activity.bm` ports Reporter's
`readActivity`. Without a publication it returns unavailable activity. A
matching tip verification can extend the publication's cutoff. Count commits
at or before the resulting time and within the UTC window. A SHA is remembered
after its first eligible commit, so an earlier ineligible row cannot suppress
a later eligible row with the same SHA.

The fold carries daily rows and a list of seen SHAs. It rebuilds the daily
rows when it increments a count. This expresses the same result with the
existing list operations. Reporter uses a set for direct SHA lookup and can
update one row by index.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/read_activity.bm > /tmp/read_activity.json
node targets/typescript/buttermilk-ts.ts /tmp/read_activity.json /tmp/read_activity
node targets/conformance/Reporter/compare-reporter-daily-counts.mjs \
  ../legacy-code/apps/reporter /tmp/read_activity/generated/read_activity.ts
```

### Returning activity status

The `Activity` output choice has an `unavailable` variant with an empty
`dailyCounts` list and an `available` variant with `verifiedThrough` and
`dailyCounts`. Both variants are constructed by Buttermilk. The external
caller reads the fields of whichever variant is returned. The platform supplies
the `TipVerification` input choice. Buttermilk matches both tags and reads the
tip and check time when verification is available.

## Reporter calendar windows

`targets/conformance/Reporter/calendar_activity.bm` ports Reporter's
`activityDateWindow` and `countedActivityWindow`. The platform supplies a typed
period. A rolling period uses the 30-day activity window. A month period
supplies its already-resolved inclusive UTC endpoints.

The counted window keeps the display window's start and takes the earlier
of its last day and the UTC day of the cutoff. If the cutoff is before the
first day, the counted window has its end before its start, as in Reporter.
The full display window stays available separately.

The TypeScript comparison lets Reporter's month parser build the inputs at
the boundary. It checks the selected window and the counted window, including
a leap February, a year boundary, and cutoffs before and after the month.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/calendar_activity.bm > /tmp/calendar_activity.json
node targets/typescript/buttermilk-ts.ts /tmp/calendar_activity.json /tmp/calendar_activity
node targets/conformance/Reporter/compare-reporter-calendar-windows.mjs \
  ../legacy-code/apps/reporter /tmp/calendar_activity/generated/calendar_activity.ts
```

## Reporter repository coverage

`targets/conformance/Reporter/repository_activity.bm` keeps the display window
separate from a repository's available days. A rolling response uses the full
rolling window. A monthly response starts at the later of the first requested
day and the repository's configured history start. Its verification time is
the earlier of the current time and the publication's verification time.
When the resulting last day is before the first day, it returns no rows.

The database provides the aggregated day and count for each result row.
`repositoryActivityWithCounts` fills matching days, leaves missing days at zero,
and ignores rows outside the repository's coverage. A row with no day, as
produced by a left join with no commits, leaves the daily rows unchanged.

`repositoryActivities` assembles one result per repository. Its input follows
the database query's ordering: rows for each repository are adjacent, and
their publication metadata comes from the same snapshot. The fold buffers
those rows and flushes one result when the repository changes or the input
ends. Without a published history it returns the unavailable choice. The
repository ID and name are separate named text types.

`activityResponse` pairs the display window with the repository results. A
repository can have a shorter counted window while the response continues to
show the full selected month. The adapter formats UTC days and verification
timestamps and writes JSON.

The comparison script supplies ordered database-result fixtures to Reporter's
D1 adapter and checks the corresponding Buttermilk coverage, daily counts,
repository results, and HTTP response.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/repository_activity.bm > /tmp/repository_activity.json
node targets/typescript/buttermilk-ts.ts /tmp/repository_activity.json /tmp/repository_activity
node targets/conformance/Reporter/compare-reporter-activity-assembly.mjs \
  ../legacy-code/apps/reporter /tmp/repository_activity/generated/repository_activity.ts
```

## Reporter daily scheduling

`targets/conformance/Reporter/refresh_schedule.bm` checks the UTC day of a
nonnegative Unix timestamp. A daily check is due at or after 00:10 UTC when
there is no previous check or the stored day is earlier than today. Discovery
records the current day only when the check is due and the outcome is complete.
An incomplete or failed attempt leaves the stored day as it was.

The fixture comparison checks the ten-minute boundary, earlier and later
stored days, and all three discovery outcomes against Reporter.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/refresh_schedule.bm > /tmp/refresh_schedule.json
node targets/typescript/buttermilk-ts.ts /tmp/refresh_schedule.json /tmp/refresh_schedule
node targets/conformance/Reporter/compare-reporter-refresh-schedule.mjs \
  ../legacy-code/apps/reporter /tmp/refresh_schedule/generated/refresh_schedule.ts
```

The same example ports push and tip-check transitions. A push queues work
only for the tracked repository and branch. A failed or premature tip check
leaves the state alone. A due check records the day and either verifies the
existing tip or queues a refresh. The caller maps the counter limit outcome
to the range error Reporter raises when another request cannot be represented.

## Reporter installation access

`targets/conformance/Reporter/installation_access.bm` applies access changes
only to the installation that received the event. A suspended installation
moves to awaiting verification on reinstatement and becomes active when access
is verified. Sync is blocked for the matching installation while it is
suspended or awaiting verification.

Only complete discovery can propose removing a monitored repository. The
installation must allow syncing and the repository must be absent from the
discovered IDs. A pure fold checks those IDs. The caller receives a removal
decision and is responsible for any storage operation.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/installation_access.bm > /tmp/installation_access.json
node targets/typescript/buttermilk-ts.ts /tmp/installation_access.json /tmp/installation_access
node targets/conformance/Reporter/compare-reporter-installation-access.mjs \
  ../legacy-code/apps/reporter /tmp/installation_access/generated/installation_access.ts
```

## Reporter import leases

`targets/conformance/Reporter/import_lease.bm` ports the lease transitions.
A claim succeeds when there is no lease or the current lease has expired.
It increments the last lease ID and grants five minutes. A lease expires
at its deadline, and cleanup clears only the lease itself.

Renewal requires the repository ID, lease ID, and import revision to match,
and the lease must still be live. If sixty seconds or less remain, renewal
moves the deadline to five minutes from the current time. Otherwise the
lease stays as it is. The port reports the same numeric limit failures as
Reporter for the lease ID, renewal window, and expiry timestamp. The write guard
rejects a numeric lease ID or revision that is smaller or larger than the stored
value. Numeric equality is currently unavailable in `if` predicates.

The lease state contains the fields these rules read or update. The Worker
owns the atomic database write and preserves the rest of the import state.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/import_lease.bm > /tmp/import_lease.json
node targets/typescript/buttermilk-ts.ts /tmp/import_lease.json /tmp/import_lease
node targets/conformance/Reporter/compare-reporter-import-lease.mjs \
  ../legacy-code/apps/reporter /tmp/import_lease/generated/import_lease.ts
```

## Reporter import checkpoints

The checkpoint port captures the repository, branch, pinned tip, cutoff and
optional first UTC day. A page observation must have a valid continuation
and a timestamp and SHA for each commit. To save, the page must match the
checkpoint scope and expected URL, and its next URL must not repeat the
current URL or one already saved.

Starting and saving use the same lease and revision guard as renewal. A
successful start or save advances the revision once. Rejected operations
preserve the checkpoint; a successful write with an unrepresentable next
revision produces a range outcome. Reporter still parses GitHub transport
values and commits the guarded database write.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/import_checkpoint.bm > /tmp/import_checkpoint.json
node targets/typescript/buttermilk-ts.ts /tmp/import_checkpoint.json /tmp/import_checkpoint
node targets/conformance/Reporter/compare-reporter-import-checkpoint.mjs \
  ../legacy-code/apps/reporter /tmp/import_checkpoint/generated/import_checkpoint.ts
```

## Reporter import lifecycle

Restart replaces an unfinished import only when GitHub confirms that its
pinned tip disappeared, the new tip differs, the lease still permits the
write, and the replacement job ID is free. It preserves published history
and schedules the abandoned job for cleanup.

Publication checks the lease and active job before it prepares the history.
A successful publication releases the lease, advances the revision, and
queues the previous publication for cleanup. Cleanup skips active and
published jobs. Disconnection stops the active import and reports whether
there is an unpublished import to remove.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/import_lifecycle.bm > /tmp/import_lifecycle.json
node targets/typescript/buttermilk-ts.ts /tmp/import_lifecycle.json /tmp/import_lifecycle
node targets/conformance/Reporter/compare-reporter-import-lifecycle.mjs \
  ../legacy-code/apps/reporter /tmp/import_lifecycle/generated/import_lifecycle.ts
```

## Reporter recovery and refresh completion

A rate limit can pause every read under an installation. The deadline is
the latest of the existing pause, the server reset, and the retry delay from
the observation. If the server gives neither hint, Reporter waits sixty
seconds. Page eligibility combines the retry deadline, the installation
pause, and the installation access decision.

Access recovery allows one replacement token after rejection. Outage tracking
opens one incident after two consecutive blocked slots and closes it when it
observes recovery. The refresh completion rule advances only to a request
between the last completion and the latest request, inclusive at the upper
end. The Reporter example uses its full safe integer counter range.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/recovery_policy.bm > /tmp/recovery_policy.json
node targets/typescript/buttermilk-ts.ts /tmp/recovery_policy.json /tmp/recovery_policy
node targets/conformance/Reporter/compare-reporter-recovery-policy.mjs \
  ../legacy-code/apps/reporter /tmp/recovery_policy/generated/recovery_policy.ts
```

## Reporter repository onboarding

An inserted repository starts monitored with default branch settings, full
history, and refresh request one. A duplicate delivery preserves its
configuration and adds no first backfill. A failed registration leaves
the repository alone and requests delivery retry.

Authenticated discovery can reconnect an unmonitored repository or update
its name when the installation matches. Reconnection preserves the import
settings and requests another refresh. The catalog fold applies observations
in order. The Worker remains responsible for committing registration and
dispatching first-backfill messages.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/repository_onboarding.bm > /tmp/repository_onboarding.json
node targets/typescript/buttermilk-ts.ts /tmp/repository_onboarding.json /tmp/repository_onboarding
node targets/conformance/Reporter/compare-reporter-repository-onboarding.mjs \
  ../legacy-code/apps/reporter /tmp/repository_onboarding/generated/repository_onboarding.ts
```

## Reporter Worker decisions

The Worker drives asynchronous reads and writes. It hands the results to
Buttermilk at the decision points: claim, pin, page, progress write, queue
delivery, and webhook registration. A successful claim without a checkpoint
resolves a tip. A tip check or a matching current tip records verification.
Changed history under the same settings is compared before choosing full
or incremental fetching. At the delivery boundary, only a completed
checkpoint can publish.

Read failures can request an installation pause, a replacement token, or a
bounded page retry. A guarded write that fails leaves the durable checkpoint
in the database. The Worker performs queue acknowledgement, retry, logging,
and cleanup using the typed decisions.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/worker_dispatch.bm > /tmp/worker_dispatch.json
node targets/typescript/buttermilk-ts.ts /tmp/worker_dispatch.json /tmp/worker_dispatch
node targets/conformance/Reporter/compare-reporter-worker-dispatch.mjs \
  ../legacy-code/apps/reporter /tmp/worker_dispatch/generated/worker_dispatch.ts
```

## Reporter work eligibility

A hosted import is eligible only when the repository is monitored, its
installation allows requests, and no live lease already owns the job.
A pending refresh takes priority. Otherwise a published repository is
eligible for its daily tip check. D1 evaluates the equivalent predicate
inside its claim transaction. Discovery disconnects only a repository not
observed in the completed scan. Hourly dispatch counts each successful send
and reports failed sends without completing the underlying refresh.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/Reporter/work_eligibility.bm > /tmp/work_eligibility.json
node targets/typescript/buttermilk-ts.ts /tmp/work_eligibility.json /tmp/work_eligibility
node targets/conformance/Reporter/compare-reporter-work-eligibility.mjs \
  ../legacy-code/apps/reporter /tmp/work_eligibility/generated/work_eligibility.ts
```
