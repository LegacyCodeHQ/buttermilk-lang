# Targets

**Status:** Decided

Buttermilk runs by becoming another language. The language's own toolchain ends
at a checked intermediate representation, the IR; each target is a separate tool
that turns the IR into its language.

## Decided so far

- **Our own IR**, defined in Lean, rather than another language's: Dafny was
  considered, as a later target behind the IR rather than in its place.
- **The IR stays close to Buttermilk.** Buttermilk is a domain modelling language,
  so the IR keeps the model: nominal types, types with parts, types with choices,
  operations, and what each function needs. Lower-level IRs (LLVM, WebAssembly)
  throw that away, and each target needs it to write idiomatic code:

| Buttermilk          | TypeScript       | Go                      | Java                         | Rust                 | Swift                | Dart |
| ------------------- | ---------------- | ----------------------- | ---------------------------- | -------------------- | -------------------- | ---- |
| `type Meters: int`   | branded type     | `type Meters int32`     | `record Meters(int value)`   | `struct Meters(pub i32)` | `struct Meters` with an `Int32` | `class Meters` with an `int` |
| `type Body: string`  | branded type     | `type Body string`      | `record Body(String value)`  | `struct Body(pub String)` | `struct Body` with a `String` | `class Body` with a `String` |
| parts               | object type      | `struct`                | `record`                     | `struct`             | `struct`             | `class` |
| choices             | tagged union     | interface + structs     | `sealed interface` + records | `enum`               | `enum`               | `sealed class` + classes, or an `enum` |
| `contract Console`  | an interface     | an interface            | an interface                 | a trait              | a protocol           | an interface |
| `needs { Console }` | a parameter      | an interface parameter  | an interface parameter       | a `&mut dyn` parameter | an `any` parameter | an interface parameter |

- **Targets of different paradigms:** TypeScript, Go and Java, then Rust, then Swift, then Dart.
  If the model comes out idiomatic in each, it holds.
- **Platforms diverge on purpose.** Each target writes what is idiomatic in its
  language: Go prints a `Point` as `{3 7}`, TypeScript as `{ x: 3, y: 7 }`. Where
  a platform has to differ, the difference is information about the language, not
  something to hide.
- **Logic is generated; the boundary is the agent's.** A target writes into two
  folders ([Generated and agent code](#generated-and-agent-code)).
- **One recording underneath.** Each target also writes `show`, which writes a
  value in Buttermilk's format. The check compiles each target with
  implementations that record every call, `Console.print((x = 3, y = 7))`, and
  compares the recording with the Lean reference's.
- **Order:** design the IR ([The IR](./ir)); move TypeScript onto it with the same
  output; then add Go, then Java ([Java](./java)), then Rust ([Rust](./rust)), then Swift
  ([Swift](./swift)), then Dart ([Dart](./dart)).

## Branch selection for a long comparison

Reporter rejects a write when its guard revision is less than the current
revision. The generators compare the two signed values and produce the
`holds` or `fails` tag. The selection on that tag evaluates the corresponding
branch and passes its result to the rest of the function.

TypeScript compares `bigint` values in integer order. Go compares `int64`
values, and Java compares the `long` fields of its records. Signed 64-bit
values keep their integer order in all three representations.
[ECMAScript BigInt comparison](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-bigint-lessthan) ·
[Go comparison operators](https://go.dev/ref/spec#Comparison_operators) ·
[Java numerical comparison operators](https://docs.oracle.com/javase/specs/jls/se21/html/jls-15.html#jls-15.20.1)

The Lean proof relates those comparison models to the arm selected by the IR
for `long` less-than. The conformance example runs the emitted code and checks
the return and the selected branch's platform call. It includes adjacent
revisions above the TypeScript `number` safe integer range.

## Matching a lease and reading its fields

Reporter matches a lease with the two choices `noLease` and `held`. The
`held` arm reads the ID and expiry from the same value it matched in `import_lease.bm`.

TypeScript switches on the tagged object's discriminator. Go switches on
the concrete type in the choice interface. Java switches on the record type.
Each case reads the named fields of the matched value. The Lean model observes
the corresponding tag and two values from these representations, proves that
both signed 64-bit fields keep their values, and relates that observation to
arm selection and field reads in the IR. The conformance example exercises
both tags and observes each field separately in emitted code.

## Reporter's live lease rule

`liveLease` returns the current held lease exactly when the guard names the
same repository, revision, and lease ID, and the current time is strictly
before expiry. It returns `noLease` when the lease is absent or any of those
checks fails. The lease stops being live at the expiry timestamp itself.

The checked `leaseValidity` contracts exclude a live lease for an ID
mismatch, a revision mismatch, or a time at or after expiry. The ID and
revision guarantees each cover both possible strict orderings. The live
lease rule uses this decision after confirming the repository and finding
a held lease.

The application proof checks the IR obtained from Reporter's actual Buttermilk
source against this rule. Conformance tests exercise the generated entry point
that uses the guard, including mismatched values and the expiry boundary.

### Checking the emitted live lease guard

The four target gates require Reporter's `liveLease`. They also check other
functions in their supported IR subset. Go parses the declaration and compares
tokens with an IR-derived reference. Java parses both methods and compares
the compiler's normalized rendering. Rust compares the top-level declaration's
tokens. TypeScript checks the generated syntax tree against the IR.

The checks cover local bindings, operand order, field reads, and branch
results. The Go, Java, and Rust checks ignore spacing and comments and
also require coverage of Reporter's nested `compareHistory` match. The
conformance harnesses compile and run all the emitted Reporter tests.

## Reporter's retry access and pause deadlines

The page gate excludes an allowed request when installation access is blocked.
For an installation with a quota pause, `pauseAccessAt` excludes requests
before the deadline and allows them at the deadline. The lowered application
proof follows that decision through installation identity and retry eligibility
to show that an active pause also blocks the full request.

## Reporter's installation access transitions

For the same installation, suspension blocks sync, restoring suspended access
leaves it blocked until verification, and verifying awaiting access enables
sync. The checked contracts cover both the phase change and its sync decision.
The lowered check composes the two functions with the same installation ID.

## Reporter's refresh plan

An inconclusive comparison defers the refresh. The entry point checks this
guarantee for all published and pinned commit IDs. A completed comparison
also defers when its base differs from the published tip or its head
differs from the pinned tip. Each guard first selects `compared`, then
checks the corresponding field.

For a comparison of the requested pair, a published tip that is also the
merge base yields a delta with the published base and pinned head. A
different merge base yields a rebuild at that same pinned head. The
guarantees check the returned choices and their commit identifiers.

## Checking an emitted list fold

The four target gates check the emitted pure list fold in Reporter's
`deduplicate` function against its checked IR. The reference follows
the input list, initial accumulator, selected loop body, update, and
returned accumulator. The body may use pure helpers and append to a list.

The generated programs also run the deduplication tests for an empty
list, first-appearance order, duplicate commits, and conflicting
timestamps.

The `trace` list fold in `folds.bm` checks a void platform call in a
loop. Each target's reference fixes the call inside the loop, passes the
current item, and places the call before the accumulator update. The
runtime tests check calls with `3`, `1`, and `2` in order and result `6`.
An empty list makes zero calls and returns the seed.

### Checking Reporter's nested sort loops

The four target gates check the emitted `sortCommits` entry point
against its IR. For each incoming commit, the inner fold walks the
sorted list. It compares the incoming SHA with the existing SHA only
while insertion is pending. Once placed, the commit stays in the list
and the rest of the inner fold copies the remaining entries. The
outer fold carries the resulting list into the next iteration.

The generated tests compare the call trace and sorted result with the
Lean evaluator. They cover equal SHAs keeping their input order and
the comparison calls stopping after insertion.

## Checking an emitted range fold

The four target gates compare the emitted range folds in `folds.bm`
with references from their checked IR. The loop takes the collection
and seed once, starts at the first endpoint, advances by one, and stops
before the end. The check follows the current item, the accumulator
update, the final result, and the platform call inside the trace.

The generated tests observe `2..<5` visiting `2`, `3`, and `4`, and
`2..<4` visiting just `2` and `3`. An equal pair makes no calls and
returns a nonzero seed. Near the largest signed 64-bit endpoint the
tests check both a one-item range and an empty range.

A separate runtime failure fixture supplies reversed endpoints to an
entry point. Each generated program stops with the range diagnostic
before making any call from the loop body.

### Carrying a platform result into the next iteration

A range fold can call a platform operation with the current item and
accumulator. The checked IR identifies the operation, the argument order,
and the local that receives its result. The target reference follows that
local into the accumulator update. The generated tests use a different
answer on each iteration and observe it as the accumulator in the next
call. For an empty range, they observe no calls and the original seed.

Reporter's `runBackfillPages` uses the result of a page fetch to choose
whether to save the checkpoint, recover the pinned tip, or stop making
calls inside the loop. `afterWrite` turns a successful write into the
lease for the next iteration and a rejected write into a retry outcome.
The four target gates check both declarations against the IR, including
the match arms that contain the calls and the publication after the
loop. The generated tests compare the call sequence and final outcome
with the Lean evaluator, including retries and a budget of zero.

### Checking Reporter's retry loop

The four target gates check the emitted `fetchPageWithRetry` and
`retryAction` against the checked IR. The loop starts with the given slot
and start time and iterates over the declared attempt range. It calls
`fetchOnce` only after access is allowed and the lease is renewed. On a
retry, the wait receives the failure's observation time and the deadline
from the updated retry state. That same state goes into the next iteration.

The generated tests compare the full call traces with the Lean evaluator.
They observe waits from `100` to `105` and from `105` to `135`, and check
that a blocked request or rejected renewal skips the fetch.

### Checking Reporter's lease, checkpoint, and publication decisions

The four targets check the emitted lease decisions, checkpoint writes,
and import lifecycle decisions against their IR. The checks follow the
current lease and revision into the write guard, and follow the returned
checkpoint or publication into the state that the entry point returns.
The conformance tests run the generated programs at the expiry boundary
and exercise stale guards and rejected writes. The D1 adapter's transaction
and concurrency behavior is exercised in Reporter.

### Checking Reporter's dispatch and access decisions

The four targets check the worker dispatch, repository onboarding,
installation access, and work eligibility modules against their IR.
The references follow the choice each function returns, including queue
routing, retry and acknowledgement, and which repositories are eligible
for work. They also follow the catalog update and installation status
carried into later decisions. A type and entry point can have the same
name in the source. The Go and Java references use the target spelling
of the type when that happens.

### Checking scheduling and recovery policies

The four target gates check refresh planning and completion, refresh
scheduling, recovery policy, and the retry deadline functions against the
IR. The scheduling check follows the call to the UTC day method and the
arithmetic that forms the next schedule. The retry checks follow the
cutoff comparison, the selected delay, and the returned deadline.

### Checking Reporter's history and activity

The four target gates check the history filter, deduplication, calendar
windows, activity aggregation, and UTC day conversion against the IR.
The UTC conversion check covers both the call and the method that divides
seconds by the day length. The reference checks the method in its
declaring type, where the targets place its receiver. The generated
tests include a commit just before midnight, at midnight, and after it.

## Signed division across targets

For operands in their declared signed integer range, the IR and the Go,
Java, and Rust word models give the same quotient. A nonzero divisor
truncates the quotient toward zero. The minimum signed value divided by
`-1` gives the minimum signed value. A zero divisor has no result.
[Go](https://go.dev/ref/spec#Integer_operators) ·
[Java](https://docs.oracle.com/javase/specs/jls/se21/html/jls-15.html#jls-15.17.2) ·
[Rust](https://doc.rust-lang.org/std/primitive.i64.html#method.wrapping_div)

TypeScript's `long` model divides exact BigInts and applies
`BigInt.asIntN(64, ...)` to the quotient. Lean relates that model to the
same IR rule. The TypeScript `int` path uses Number division followed by
truncation and a signed 32-bit conversion. The conformance tests
exercise that path, the signed wraparound cases, and runtime failure
on zero in both widths on every target.
[BigInt division](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-bigint-divide) ·
[BigInt.asIntN](https://tc39.es/ecma262/multipage/numbers-and-dates.html#sec-bigint.asintn)

## Checking numeric conversions and platform boundaries

The four targets check the emitted conversion functions against their IR.
The reference follows the stored integer through unwrapping, arithmetic,
and construction of the new named value. It follows the operand width even
when the arguments are reached through records or a function call.

The conversion and minute fixtures also check where the generated code calls
its boundary guards. An entry checks its ranged inputs before calling its
body's helpers. A ranged platform answer is checked as soon as it is bound
and before anything uses it. The target runtime tests exercise invalid
inputs and platform answers at those boundaries.

## Reporter's expired lease takeover

Replacing an expired held lease increments the last issued ID and sets the
expiry to the claim time plus 300 seconds. The repository and revision stay
fixed. If the old held ID is at most the last issued ID, the old guard is stale.
A guard for the new ID works before the new expiry and fails at expiry.

Lean checks the lowered claim and guard from Reporter's source. This is a
sequential transition on the state committed by the platform. Reporter also
runs D1 integration tests for concurrent claims and atomic publication.

## Generated and agent code

A target writes a program into two folders, each owned by one writer:

| Folder | Holds | Written by |
| ------ | ----- | ---------- |
| `generated/` | Everything written in Buttermilk: types, values, functions, entry points, contracts as interfaces, `show` | The target, rewritten on every run; never edited |
| `tests/` | A recorder for each contract, and a runner for each test | The target, rewritten on every run; never edited |
| `agent/` | Each contract's implementation, each platform type's conversion, and each entry point's wiring to its platform | A placeholder from the target, once; then the agent's |

- **`generated/` stands alone.** It compiles without `agent/`, and never imports
  from it. Rewriting it removes what no longer exists, a type that was removed
  included.
- **`agent/` is never overwritten.** The target adds a file only when it does not
  exist, and never changes or deletes one.
- **A placeholder marks a gap.** It compiles, so the rest builds, and fails
  loudly when run before it is written: `Console.print is not written yet`. Its
  header says who owns it, what to write, and where in the `.bm` file it comes
  from.
- **The conversions are the agent's.** `agent/main` starts the program, and the
  target writes it filled in: it calls `main` with each contract's implementation
  and the process's arguments, and exits with what it returns. Only the two
  conversions are placeholders, from the arguments to `main`'s parameter,
  `toArguments`, and from its exit code to the process's, `fromExitCode`. Each
  other entry point, such as `handle`, gets placeholders for its conversions, and
  the agent calls it from its platform.
- **A platform type is Buttermilk's view.** `generated/` writes it as plain data,
  the parts the declaration lists. The platform's real type, its framework's,
  lives in `agent/` only, with the conversions to and from Buttermilk's:
  framework request to `Request`, `Response` to framework response. That
  boundary is where values become Buttermilk's, with its types' guarantees; past
  it, the generated code relies on them.

| | TypeScript | Go | Java | Rust | Swift | Dart |
| --- | --- | --- | --- | --- | --- | --- |
| Contract `Console` | `console-impl.ts`, `ConsoleImpl` | `console_impl.go`, `ConsoleImpl` | `ConsoleImpl.java`, `ConsoleImpl` | `src/console_impl.rs`, `ConsoleImpl` | `src/ConsoleImpl.swift`, `ConsoleImpl` | `lib/console_impl.dart`, `ConsoleImpl` |
| Entry point `handle` | `handle.ts` | `handle.go` | `Handle.java` | `src/handle.rs` | `src/Handle.swift` | `lib/handle.dart` |
| Entry point `main` | `main.ts` | `main.go` | `Main.java` | `src/main.rs` | `main/main.swift` | `bin/main.dart` |

Each target writes a file of its own for each `.bm` file of the program
([Imports](../reference/imports)). Java's class for a file's values and functions is
named after it, `Points` for `points.bm`, and `Money_` for `money.bm`, which
declares a type `Money`.

A target also writes `tests/` on every run: a recorder for each contract, and a
runner that runs each test, printing what the reference prints
([Tests](../reference/tests)). `make check` compiles `generated/` with `tests/`,
runs the runner and compares its output with the reference's; it compiles
`agent/` too, to prove its placeholders compile.

The architecture, current and desired, is drawn in Strata (project Buttermilk,
group Transpiler toolchain).

## Checking a range at the boundary

A type with a range ([Types](../reference/types#a-range-of-values)) holds only
values in it. Buttermilk keeps that true for every value it makes. A value the
platform hands in is the agent's, so the generated code checks it where it
comes in, before anything relies on it:

- **An entry point's parameters**, first thing in the entry point.
- **An operation's answer**, right after the call returns it.

The check follows parts, choices and list items down to each value with a
range. A value outside its range stops the call with an error that says where it
came in, the path to it, the value and the range:
`half: now.minute: 60 is outside Minute's range 0..<60`. The agent's code is what
broke the contract, at that boundary.

| | TypeScript | Go | Java | Rust | Swift | Dart |
| --- | --- | --- | --- | --- | --- | --- |
| Error | `BoundaryError`, thrown | `BoundaryError`, a panic | `BoundaryError`, thrown | `BoundaryError`, a panic (`panic_any`) | `BoundaryError`, a `fatalError` | `BoundaryError`, thrown |

## Experimental Blood target

The [Blood](https://blood-lang.org/) generator reads checked IR for one file.
Its first output is a library. Entry functions are public and helpers are private.
An int-backed or long-backed type becomes a distinct public Blood struct
with an i32 or i64 field. A bounded integer uses a Blood refinement for
that field, so ordinary construction, including in a host service, checks
the half-open range. Wide literals retain all 64 bits. Primitive addition
and subtraction wrap at the type's signed boundary. A string-backed type has a Blood `str`
field. Generated literals preserve the text, including dollar signs that Blood
would otherwise interpolate. Records and choices containing strings own their
contents. The generator clones an owned value where a source binding or field
is used to produce another owned value, and borrows it for read-only calls and
comparisons. String equality and inequality compare the text. Their conditional
branches execute only when selected. A match on a choice borrows the
scrutinee and binds the selected arm's payload fields. Choice equality and
inequality compare tags, following the checked comparison rules.

An ordinary list becomes a nominal wrapper around a Blood vector. A list
literal constructs its items in source order. Appending returns a fresh
list, and a fold reads its input in order while replacing its accumulator at
each step. List ownership propagates through records and choices.

Lean checks function contracts before emitting IR. The stock example compares the generated result with the Lean
reference using Blood 0.0.19. A platform with supported operation parameter and
result types becomes a public Blood service. Each entry's `needs` lists its
services, and each operation call keeps its platform qualifier and its position
among the entry's steps. The host provides service implementations when it
runs the application. An operation returning `unit` becomes a Blood operation
returning `()`.

The generator rejects operations with promises or assumptions and rejects
platform-owned types before writing output. See `targets/blood/README.md` for
usage and verification limits.
