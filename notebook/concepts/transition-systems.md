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
