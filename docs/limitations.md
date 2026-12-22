# Buttermilk strengths and limitations

**Assessment date 2026-12-19.** This assessment covers Buttermilk at
`b21269a` and draws on the [Reporter port](../targets/conformance/Reporter/).

## Strengths to preserve

- **Named domain types.** A lease ID, a revision, and a timestamp remain
  distinct even when they use the same integer representation. Each type
  declares the operations it allows. [Types](../notebook/reference/types.md)
- **Exhaustive state transitions.** A `match` handles every declared choice.
  Adding a choice exposes the callers that need a decision.
  [Match](../notebook/reference/match.md)
- **Visible platform dependencies.** Entry points declare their platform
  calls. The pure rules can run independently of the Worker and D1.
  [Effects](../notebook/reference/effects.md)
- **Checked contracts.** The verifier proves supported guarantees for all
  permitted inputs. Reviewed snapshots expose changes in returns and call
  order. Generated promise tests exercise platform implementations.
  [Verification](../notebook/reference/verification.md) ·
  [Tests](../notebook/reference/tests.md) ·
  [Promises](../notebook/reference/promises.md)
- **Reusable generated code.** One source can produce TypeScript, Go, and
  Java. Reporter’s generated TypeScript reproduced byte for byte in this
  assessment, so reviewers can focus on the Buttermilk source and adapters.
  [Targets](../notebook/targets/index.md)

## Limitations and follow-up work

- [x] **Decide who owns overflow for `int` addition.** Decided on 2026-12-19.
  A sum that fits the signed 32-bit range is portable. The target owns
  the result outside that range. In the assessment, `2147483647 + 1` gave
  `2147483648` in TypeScript and Lean and `-2147483648` in Go and Java. An
  application can use an ordinary precondition when it needs a portable sum.
  [Integer overflow](../notebook/primitives/integers.md#overflow)
- [ ] **Target code generation has limited proof coverage.** The lowering
  proof covers the observations of a valid source test and its IR test. On
  2026-12-20, Lean proofs connected primitive `int` addition in the IR
  to the arithmetic used by TypeScript, Go, and Java when both operands and
  the sum fit in signed 32 bits. Rust's `wrapping_add` was connected the
  same way, and to Go's and Java's word addition on every input. Lean also connects a signed `long` less-than
  comparison to the branch selected by the IR. A lease match proof covers
  both choices and the ID and expiry read from a held lease. The TypeScript,
  Go, and Java gates check the emitted lease fixture against Lean reference
  renderings of the match model. TypeScript also checks local bindings and
  nested guards against their IR. All four targets check the emitted
  `liveLease` function. Go, Java, and Rust also check other supported pure
  matches against IR-derived references. All four compare the generated
  Reporter deduplication fold and the list and range folds in `folds.bm`
  with their IR. Conformance tests run the emitted code, including the
  range endpoints, empty ranges, and runtime rejection of reversed endpoints.
  All four also check Reporter's backfill entry point and its write-result
  helper against IR, following platform results through the selected arms
  into the next iteration. The emitted `sortCommits` check follows both
  list loops and the comparison call inside the pending insertion arm.
  The emitted retry loop check follows the access and renewal decisions,
  the wait deadline, and the retry state carried into the next attempt.
  All four targets check the lease, checkpoint, lifecycle, and publication
  modules against their IR, including their helper functions.
  The same check covers worker dispatch, onboarding, installation access,
  and work eligibility.
  Refresh planning and completion, scheduling, recovery, and retry deadline
  arithmetic also have required checks in all four target gates.
  With history filtering, activity aggregation, and UTC day conversion,
  every Reporter fixture now has required checks of its emitted functions.
  Signed division has Lean proofs for the word models and TypeScript BigInt
  model, and emitted checks and runtime success and failure cases on all four
  targets.
  The conversion and minute fixtures check primitive unwrapping and the
  entry and platform-result boundary guard calls in all four targets.
  [TypeScript](../notebook/targets/typescript.md#exact-integer-addition) ·
  [Go](../notebook/targets/go.md#exact-integer-addition) ·
  [Java](../notebook/targets/java.md#exact-integer-addition) ·
  [Rust](../notebook/targets/rust.md#exact-integer-addition) ·
  [Branch selection](../notebook/targets/index.md#branch-selection-for-a-long-comparison) ·
  [Lease match](../notebook/targets/index.md#matching-a-lease-and-reading-its-fields) ·
  [Emitted TypeScript lease match](../notebook/targets/typescript.md#checking-the-emitted-lease-match) ·
  [Checking TypeScript matches and guards](../notebook/targets/typescript.md#checking-emitted-matches) ·
  [Emitted Go lease match](../notebook/targets/go.md#checking-the-emitted-lease-match) ·
  [Emitted Java lease match](../notebook/targets/java.md#checking-the-emitted-lease-match) ·
  [Emitted live lease guard](../notebook/targets/index.md#checking-the-emitted-live-lease-guard)
- [ ] **Application-wide proof coverage is limited.** As of 2026-12-22,
  Reporter proves the backfill fetch budget, the page save and recovery
  handoffs, the restart and publication reply paths, and the initial
  checkpoint call counts. A missing checkpoint makes no calls. An initially
  ready checkpoint makes one publication call. The retry contracts cover
  denied access, rejected renewal, and terminal read replies.
  The lowered lease claim and write guard prove that a takeover rejects the
  old guard and accepts the new one strictly before expiry.
  [Backfill contracts](../targets/conformance/Reporter/backfill_pages.bm)
  · [Retry contracts](../targets/conformance/Reporter/page_retry.bm)
  · [Lease takeover](../notebook/targets/index.md#reporters-expired-lease-takeover)
- [ ] **Retry timing depends on the platform clock.** Reporter checks the
  retry deadline before creating a fetch attempt. Buttermilk verifies the
  time comparison and checks that access, renewal, and fetching use the same
  attempt. The platform waits and rechecks the clock without spending an
  attempt. The deadline helpers prove the five- and thirty-second calculations.
  If the clock goes backwards during a fetch, failure scheduling uses the
  later of its start time and failure timestamp. The general retry policy
  also proves that an early observation cannot allow a retry, across all
  slots and phases. Reporter’s eligibility parity covers every slot and time
  order, including the deadline itself. Only the comparisons matter, so
  even the Lean model’s unbounded numbers have the same order cases.
  [Page retry](../targets/conformance/Reporter/page_retry.bm)
- [ ] **Platform promise tests sample behavior.** They use sample arguments
  and try sequences with up to two earlier calls. On 2026-12-22, Reporter's
  local D1 integration tests passed concurrent claims, stale publication
  rejection, and rollback after a failed lease release. The three-way parity
  suite also passed seven publication scenarios, including stale revision,
  expiry, and preservation of prior history on rejection. Longer concurrent
  histories and live service behavior still need evidence.
  [The promises’ tests](../notebook/reference/promises.md#the-promises-tests)
- [ ] **Common conditions take extra code.** An `if` condition takes one
  comparison. Reporter compares `long`-backed IDs and revisions in both
  directions to check for equality. Use the lease guard to assess numeric
  equality and predicate composition.
  [Operations](../notebook/reference/operations.md) ·
  [Reporter lease guard](../targets/conformance/Reporter/import_lease.bm#L71)
- [ ] **Collection, text, and control-flow tools are limited.** Iteration is
  a fold over a list or a range. Early exit is deferred, and user-defined
  generics and recursion are absent. Reporter uses host code for text parsing,
  indexed lookups, and asynchronous orchestration. Evaluate which operations
  would simplify a concrete port while preserving its domain types.
  [Iteration](../notebook/reference/for.md) ·
  [Imports and the standard library](../notebook/reference/imports.md)
- [ ] **Larger modules are harder to compose.** Imported declarations share
  a program-wide namespace. A `match` also requires its subject to be a name.
  Collect real collision and binding examples before deciding how to
  extend imports or patterns. [Imports](../notebook/reference/imports.md) ·
  [Match](../notebook/reference/match.md#deferred)
- [ ] **Adapters still need review.** Reporter’s three-way parity tests cover
  queue claims and publication guards. Reporter now pins the compiler and
  enforces reproducible generation and three-way parity in its CI workflow.
  The value conversions, transaction boundaries, and longer concurrent
  histories still need review and coverage.
  [Generated and agent code](../notebook/targets/index.md#generated-and-agent-code)
