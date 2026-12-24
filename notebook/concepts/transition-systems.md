# Transition systems

**Status** Decided for the Lean model checker core.

A system lists its initial states and, for each state, the actions and
destinations available there. Two actions may reach the same destination.
A state with no actions is terminal. Exploring to depth zero visits the
initial states. Each further round includes the states already visited
and the destinations of all their outgoing actions.

For example, Welcome can lead to Login and Back can return to Welcome.
An exploration to depth two sees both screens once. An unreachable
screen stays absent. A finite depth alone gives no assurance about
what happens later.

## In Lean

`Buttermilk.TransitionSystem` accepts a successor function with a finite
list at each state. The state space itself can be infinite. The membership
theorem connects bounded exploration to paths with at most the supplied
number of steps. When a visited set contains all initial states and is
closed under every transition, a property checked there holds at every
reachable state.

## Checking a program

Decided. The separate `buttermilk-model` tool reads a checked program.
Supply a file, initial top-level value and maximum number of actions.
It finds every pure, unconditional entry point from that value's type
back to itself. Explicit `step=name` arguments instead select a subset.
Effects, extra inputs and preconditions need a richer environment and
are outside this graph. The report names the actions it checked.

The tool compares complete values. Breadth-first search records the first
shortest route to each state, checks edges even on repeat visits and
reports an open frontier as inconclusive. A failure to evaluate is an
error, never a missing transition. Use these optional checks.

- `keep=action:field` checks structural equality across that action.
- `always=function:tag` calls an unconditional pure unary function on
  every visited state and checks its result tag.
- `reach=path:tag` requires a reachable choice. Use `$` for the whole state.
- `sticky=path:tag` prevents leaving that choice once reached.
- `only=path:tag:action` restricts entry into a choice to one action.
- `goal=path:tag` checks that each state has some path to that choice.
  A user may still loop forever. This is not inevitable termination.

Paths use dots between field names. A field belonging to a different choice does
not identify a tag. The checker reports malformed observations as errors.
Exit codes are 0 for closed success, 1 for a violation, 2 for invalid
input or evaluation failure and 3 for incomplete exploration.

For example, after building with `lake build buttermilk-model` in `lean/`,
run the following from that directory with the path to Autopush.

```sh
.lake/build/bin/buttermilk-model autopush.bm firstConfiguration 4 \
  step=advanceOnboarding step=backOnboarding \
  keep=backOnboarding:policy keep=backOnboarding:repositories \
  only=onboarding:onboarded:advanceOnboarding sticky=onboarding:onboarded \
  goal=onboarding:onboarded
```

This checks navigation from the specified configuration. It excludes
repository dialog effects and does not distinguish UI buttons wired to
the same action. The executable checks are tested separately from the
general Lean theorem about closed sets.

## Coverage and shortest counterexamples

Decided. Reports count retained edges per action, flag unused actions,
and list unselected eligible pure transitions. For entries exercised by
a case or probe, report which other named platform fixtures were omitted.
A supplied answer counts as used only if its call was made. These counts
describe the selected test inputs, not every possible platform response.
Use `coverage=path` to list missing choices at a state field. A missing
choice is unreachable only after closure, otherwise it is unseen so far.

Each failed state or edge rule carries its first breadth-first witness.
The summary selects the shortest of those paths across all checks, with
ties in check order. Unreachable targets and standalone probes have no
navigation witness. All failures remain visible.

## Finite inputs, responses and replay

Decided. A named test supplies one concrete set of input values and
platform answers. No platform is contacted. Each case is a distinct
action, even when two answers lead to the same state. Coverage is
limited to the selected cases and the explicit environmental guards.

- `case=test:field` replaces the first argument of the test call with
  the visited state, keeps the remaining inputs and answers, and reads
  the successor from the specified result field (or `$` for the result).
  The entry must accept that state without preconditions and the field
  must have the state type. Combine cases with explicit `step` arguments
  to include ordinary navigation. Missing answers are errors.
- `probe=test:path:tag` checks a standalone test response, without
  inventing a state change for a platform read.
- `when=action:path:tag` enables an action only in matching states.
  Multiple guards on one action must all hold.
- `deadlock` rejects states with no enabled action. An enabled self-loop
  counts. `terminal=path:tag` exempts a finished state from this check.
- `pair=first:second:field` compares a field before and after every
  enabled two-action sequence with those labels, including cycles.
- `commute=first:second` compares the complete end states of the two
  orders. It checks each visited state that has both two-action paths in
  the graph. Name two distinct actions. On a closed graph, the assertion
  fails if no state has both paths. A differing pair reports both paths
  and their end states. An open frontier remains inconclusive if no
  counterexample was found.
- `replay=a,b,c` executes that exact sequence again from the initial
  value, listing the state and platform calls at each step. Keep the
  original action and guard options. Disabled or unknown steps are errors.
  The checker also replays counterexample paths automatically and checks
  that they reach the reported state. Manual replay is independent of search depth.

For Autopush, add the following arguments to the navigation example
and omit its single-action completion restriction because successful
repository submission can also complete onboarding.

```sh
case=successfulAddFinishesSetup:configuration \
case=failedAddKeepsDialogOpen:configuration \
when=successfulAddFinishesSetup:onboarding.step:repositoryStep \
when=failedAddKeepsDialogOpen:onboarding.step:repositoryStep \
probe=refreshReadsDenied:permission:denied deadlock \
pair=failedAddKeepsDialogOpen:successfulAddFinishesSetup:policy \
replay=advanceOnboarding,advanceOnboarding,advanceOnboarding,failedAddKeepsDialogOpen,successfulAddFinishesSetup
```

## Certifying a search report

Decided. Before reporting a graph, check each recorded route against
its labeled transitions from the initial state. Each route must fit the
bound. The initial state needs a zero-length route. From a route shorter
than the bound, each outgoing edge must have a destination with a route
at most one step longer. These conditions imply that every reported
route works and every bounded reachable state appears. This claim is
relative to the supplied successor relation. It does not prove that the
configured inputs exhaust the environment.

## Saving checks

Decided. Run `buttermilk-model --config path/to/navigation.model`.
Write one argument per line, starting with the program file, initial
value and depth. Paths are relative to the configuration file. Blank
lines and lines starting with a hash are ignored. Arguments are literal,
so a dollar sign needs no escaping. No shell commands are evaluated.
A saved regression must include a check and must close its search.
Failures, incomplete runs and unreadable configurations all fail the build.

```text
navigation.bm
initial
2
goal=$:done
deadlock
```

The repository runs saved examples in `models/` through `make model-check`
as part of the same full check locally and in CI. Application repositories
own their configurations and invoke the same command in their own checks.

## Universal equations

Decided. A finite search from one initial value cannot establish preservation
for every possible payload. A separate symbolic check over the checked
program's IR can. Each variable stands for an arbitrary result, including an
unbounded list or record. A repeated name must denote the same value. The
checker can copy such values but cannot branch on their contents. When it
cannot justify a step it refuses the equation.

A conditional equation may specify one exact helper application as a premise,
including all its arguments and its result. A platform answer likewise fixes
the operation and arguments. Both can contain variables. The conclusion is
conditional on that helper result and that answer. The check must observe the
specified platform call and the exact return value. No operating system is
contacted. Cases for a choice must cover its declared alternatives to claim
exhaustiveness.

In Lean, a successful symbolic evaluation carries a derivation in the existing
IR relations under every substitution satisfying the premise. This checks
the program after lowering. It does not establish correctness of a backend.

Use `buttermilk-model --equations program.bm rules.json`. The JSON file
contains an ordered array of rows. A `shape` row checks the exact fields
or alternatives in declaration order. A `let` row names a reusable
template starting with `@`. A `value` row checks a global. A `prove` row
gives a unique label, function, arguments, expected result and optional
premises. For example, for a program with a two-way choice and an identity
function the following is a complete file.

```json
[
  ["shape", "State", "active|done"],
  ["prove", "identity", "keep", ["$state"], "$state"]
]
```

A bare string names a nullary tag. Arrays contain a tag name followed
by alternating field names and templates, using the empty string for
records. The empty array is an empty list. Dollar names are universal
variables. Literal text is unsupported. A final
`["given", "helper", ["$input"], "$reply"]` assumes the helper result
for just that argument. An `["answer", "Service", "read", [], "$reply"]`
row within the equation requires exactly one such call. Unsupported
expressions, missing fields, unexpected calls and mismatches fail closed.

## Searching and extending arbitrary lists

Decided. Check a membership function by proving its initial value, collection,
iteration and return value against the lowered function. On equal text keys
an iteration must return the hit tag. On unequal keys it must retain the
accumulator, including a previous hit. Induction then covers empty lists,
duplicates, and keys in any position. For a record list the item template
marks the compared field with `$key`. Other fields remain arbitrary.

Appending an item gives the entire old list in order followed by that item.
Its key is therefore present. If the earlier search missed and the original
keys were distinct, the extended keys remain distinct. Multiple exact helper
premises let an equation describe one combination of search results. The
append premise binds the exact list, item and extended result. Unsupported
loop forms fail closed.

Use `["membership","contains","$key","present","absent"]` for a list
of text keys. For a record list use an ordered template such as
`["","id","$key","name","$name"]`. The checker requires every field
and distinct variables, so the pattern cannot filter the input list.
A `given` premise selects one of the two proved results at a call site.
Each equation is conditional on its premises. Cover both outcomes
and all relevant alternatives when specifying the caller.

Within an equation, `["append","$before","@item","$after"]` gives
the fresh variable `$after` the meaning of the old list followed by that
one item. Use independent names for the result and inputs. Numeric
templates denote integers. A nonempty list literal starts with
`"#list"` followed by its items. In Lean, `Membership.afterAppend`
connects a certified miss to a hit on the extended list, and to
preservation of distinct keys for the same item pattern.

### Selective list edits (Decided)

A filter drops every matching text key. An update replaces every match using
the supplied value. Both copy other rows in order, even for duplicate keys.
Check both outcomes of a symbolic iteration and lift them by induction over
the lowered fold. A bounded sample alone would miss longer lists. The JSON
equations describe the row and optional replacement without changing source syntax.

### Nested effectful maps (Decided)

Check each iteration against a row template, including its ordered calls.
A guarded map checks both outcomes of text equality. A nested map can
use a different accumulator and row shape. Prove the relation for any
number of iterations, with the enclosing environment and platform answers
fixed. Reject unexpected calls, changes to the seed or an extra append.

### Nested equation inputs (Decided)

Use the existing JSON equation file to describe a parent row and a child
row. Each has a text `$key`. The parent's `$children` is a list. The
child's `$value` names the field inspected or replaced. All other fields
are independent variables. Check every field against the program's type
declarations before accepting an equation. A repeated variable would
exclude rows in which the two fields differ.

For a conditional change, list each possible value tag once with a Boolean
saying whether it triggers a change. Instantiate its payload fields with
independent variables so a particular payload cannot restrict the proof.
Reject missing or duplicate cases. This leaves the source language alone.

### Membership in the last matching row (Decided)

When several outer rows have the same key, only the last matching row's
children determine the result. A later empty list therefore cancels an
earlier hit. No matching row yields the miss tag. Certify the inner
membership function first, then prove that the outer lowered loop replaces
its answer on equality and carries it forward on inequality. Induction
over both lists covers duplicates and arbitrary lengths.

### An existential test across nested lists (Decided)

When both text keys match, a tag classifier can turn a negative answer
positive. A positive answer must survive every later row, including an
unchanged duplicate. Check the lowered comparisons, the helper on every
declared tag template, and both seeds. Prove the result by induction on
each list. Testing short lists alone cannot justify the duplicate rule.

### Updating a field under two keys (Decided)

A keyed edit on a list of parents and their lists of children visits every
match, including duplicates. It replaces only the selected field of a child
when both text keys match. Empty lists, order, other parents, sibling rows,
and arbitrary payloads must survive. Check both comparisons and both folds
on the lowered program. Induct over each list and instantiate independent
row templates with arbitrary field values. The inner iteration captures the
outer environment separately so names reused across templates cannot alias.

### Deadlines and ordered collection (Decided)

Check an inclusive deadline on both sides of the boundary. The clock and
start are independent numeric inputs. A long addition uses the language's
signed wrapping arithmetic. Its usual elapsed-time interpretation requires
the sum to fit. Reject changes to the offset, operand order or comparison.

For a pure list fold, specify the input, seed and what each row contributes
under stated helper results. For any length, including zero, the output is
the seed followed by those contributions in order. Every row must fit a
declared case. This conditional guarantee does not prove the helper results
or exhaustiveness of a caller's cases. Check those separately.

### Guarded deadlines and notification batches (Decided)

For nonnegative delays, check the latest safe start before adding. If
the deadline exceeds the largest signed long, no representable clock can
reach it. On every representable input the guarded answer must coincide
with mathematical addition, including equality at the last minute.

A batch has an empty tag or a tag with a nonempty list. Check skipping,
starting and extending the batch, then carrying it through a list of groups.
For arbitrary input lengths the result contains the seed followed by the
declared contributions in order. Group contributions depend on separately
verified helper results, just as ordered collection depends on predicates.

In an equations file, `safeDeadline` takes the same arguments as
`deadline`. It checks three paths, including the out-of-range path
where adding would wrap. The result is proved in `SafeDeadline.lean`.

A `batch` equation names the function, argument templates, source, seed,
empty tag, populated tag, list field and cases. A case contributes
`[]` or a singleton under its helper premises. A `group` case passes
`$before` to a helper and takes `$after` as its result. The induction in
`Batch.lean` assumes each group helper returns the incoming batch with
that group's contribution appended, for every incoming batch. Verify
that premise with a second equation for the helper. The checker does
not infer coverage or automatically discharge helper premises.

### Numeric branches and finite tables (Decided)

An equation may assume the result of a strict or inclusive numeric
comparison. Check its operator, operand templates and truth value against
the actual conditional. A conditional proof only applies where those
premises hold. Cover the remaining cases separately.

For a finite table, fix all but the last argument and give successive
exclusive upper bounds and constant results starting at zero. Require
nonempty adjacent intervals. Evaluate every index in the lowered program
and use evaluator soundness to prove the indicated result throughout
each interval. The caller must cover every fixed argument and the full
domain. No claim is made about values beyond the last bound.

Use `["<","$previous","$current",true]` or
`["<=","$current","$previous",false]` as a premise of `prove`.
For example, `["table","before",[1],[[2,"no"],[4,"yes"]]]` checks
`before(1,i)` for 0 through 3. Fixed arguments and results are concrete
values. Bounds are limited to 65536 to bound work per table.

### Classifying a list by a choice field (Decided)

A pure fold can answer three questions in one pass. Is the list empty?
If it contains rows, does at least one row have a marked choice, or are
all rows ordinary? A later ordinary row must never erase a previous hit.

Use `["classify","classifyRows","kind",["empty","ordinary","hit"],["important"]]`
in an equations file. The function takes one list of records. The named
field must be a choice with no payloads. The three distinct result tags
name the empty, nonempty without a hit, and any-hit cases in that order.
The final list names the marked alternatives. Reject unknown or duplicate
names. Check every field alternative against each possible prior state,
with arbitrary values for the other fields. Check the actual input, seed
and returned accumulator. Induction over the list then covers any length,
order and repetitions. This check makes no claim about how the caller
constructed the list. Use ordered collection to check that separately.

## Equations for nested accumulators

Decided. A fold equation names the input, initial accumulator, final
accumulator and one or more symbolic step cases. Each case checks the
actual loop body, including the order of calls and nested loops. The
empty input preserves the seed. For longer inputs each step must consume
the previous result in the same enclosing scope and with the same
platform answers. This lets a record carry several independent lists.

The certificate is conditional on a chain of matching cases, just as
a map requires matching rows. Review case coverage and helper premises
separately. A successful case check alone does not imply exhaustiveness.

## Independent identity comparisons

Decided. A symbolic equation can give a separate equality premise for
each pair of text operands. For example, matching the folder does not
imply matching the branch. Each premise uses the equality operation of
the lowered program after substitution. Reject duplicate premises and
fail if an evaluated comparison has no premise. Specialized lookup
certificates keep their existing key and needle convention.

## Bounding platform calls

Decided. An equation may bound the combined number of calls to named
operations of one platform, for a function or one iteration of a named
fold path. Count requests with and without returned values. Add counts
in sequence and take the maximum across exclusive arms. A nested fold
has arbitrary length, so require zero matching calls in its body.
This deliberately conservative check covers every completed execution
of the selected lowered body, independent of answers or example traces.
It says nothing about delivery or retries inside a platform adapter.

## Checking several suites against one program

Decided. `buttermilk-model --batch FILE CONFIG OUT RULES...` checks one
program and its imported sources once per invocation. The saved model must
refer to that program. Each equations file starts with fresh bindings, so
two suites can use the same name without sharing assumptions. A failed
suite, failed model check or snapshot difference fails the run.

The batch uses the same lowered program for the snapshot recordings,
reference output and target IR. Use a fresh output directory for each run
and consume its files only after success. Nothing is cached across edits.
