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

This interface takes an explicit model. Extracting a system from a
Buttermilk program and reporting paths to the user are deferred.
