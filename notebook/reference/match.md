# Match

**Status:** Matches in function bodies are checked and lowered to IR. The Lean
IR runner and the TypeScript, Go, and Java targets can run selected arms from
IR. Lean also has a pure source evaluator for matches, with a proof that
successful evaluation follows the source rules.

A match chooses a value by looking at the tag of a [value with choices](./types#types-with-choices). Each arm starts with a tag. For a subject written as a name or path, ordinary dot access in the arm reads the parts declared by that tag.

```bm
type CommitSha: string
type TipComparison: inconclusive | compared(base: CommitSha, head: CommitSha, mergeBase: CommitSha)
type ComparedHead: unknown | known(sha: CommitSha)

entry fn comparedHead(comparison: TipComparison): ComparedHead {
  return match comparison {
    inconclusive => unknown
    compared => {
      let sha: CommitSha = comparison.head
      known(sha = sha)
    }
  }
}
```

Inside `compared`, `comparison.head` is a `CommitSha`. The `inconclusive` arm has no access to that part. The result of either arm fits `ComparedHead`, the function's declared result type.

## Rules

| ID | Rule |
| -- | ---- |
| MA1 | The value after `match` is a name in scope, [parts it leads to](#matching-on-a-part), or a [direct function call](#matching-on-a-call). Its type has choices. |
| MA2 | Each tag of that type has exactly one arm. |
| MA3 | Inside an arm, the matched name or path exposes the parts of that arm's tag. This access ends with the arm. |
| MA4 | An arm gives a value expression or a block ending in a value expression. The final expression fits the type expected at the match. |
| MA5 | An arm block can declare local values. Its local names are in scope only in that block. Platform calls follow the enclosing function's rules and declared needs. |
| MA6 | Only the selected arm runs. Its final expression supplies the value of the match. |

A block has the same value as its final expression with its preceding steps in effect. For example, the `compared` arm can also be written as `compared => known(sha = comparison.head)`. A pure function's arm is pure. An entry point's arm can call a platform operation using the usual rules for platform calls.

The subject is read once. A local binding or parameter takes precedence over a
top-level value of the same name. A pure match evaluates the selected arm's
bindings in order, then evaluates its final expression in that arm's scope.

A platform call in a selected arm happens while the match is being evaluated.
The enclosing expression follows the usual [left-to-right evaluation order](./values#evaluation-order).
The program's dependency check includes every arm and respects the local names
introduced by each arm's steps.
Calls in each arm are checked against their contracts in the scope of that arm.
An arm's local binding must be read by a later step or by its final expression.
When a contract needs an integer bound for a pure match, the verifier joins the
bounds from all arms. If any arm has no proven bound, the match has no proven
bound.

## Matching on a part

A match can name a part directly. Inside an arm, the same path reads the parts of
that arm's tag:

```bm
type Note: string
type State: todo | blocked(note: Note)
type Task: (state: State)

entry fn note(task: Task): Note {
  return match task.state {
    todo => "ready"
    blocked => task.state.note
  }
}
```

This means the same as binding the part first. `File.resolve` writes the binding, and
each `task.state` that starts a path in an arm reads it:

```bm
type Note: string
type State: todo | blocked(note: Note)
type Task: (state: State)

entry fn note(task: Task): Note {
  let taskState: State = task.state
  return match taskState {
    todo => "ready"
    blocked => taskState.note
  }
}
```

- The checker, the verifier, the evaluator and the IR all see a match on a name, so
  the rules and proofs above apply unchanged. A match on a part has no meaning of its
  own in `Eval.lean`. That it means the same as the binding is how it is defined, not
  something proved.
- The binding goes just before the step that holds the match, in the same block. An arm
  or a loop body without a block gets one. Reading parts calls no platform and always
  gives a value, so reading them early changes no result.
- The new value's name joins the path's words. It gets a number when the file already
  uses that name. Generated code shows the name; errors show the path as written.
- Matches nest: inside the `blocked` arm, `match task.state.reason { … }` matches a part
  of the matched part.

## Matching on a call

A direct call such as `match lookup(key) { … }` evaluates its arguments
from left to right, calls the function once, and chooses the arm for the
returned tag. The function's declared result type supplies the choices.
The call uses the same argument and precondition checks as any other call.
It runs where the match is evaluated, so a call in an unselected arm or
branch does not run. Arm tags use the existing exhaustive match rules.

```bm
type CatalogKey: known | unknown
type Lookup: found | missing
type Decision: proceed | unavailable

fn lookup(key: CatalogKey): Lookup {
  return match key {
    known => found
    unknown => missing
  }
}

entry fn decide(key: CatalogKey): Decision {
  return match lookup(key) {
    found => proceed
    missing => unavailable
  }
}
```

A call does not introduce a name that an arm can refer to. To read parts
of the returned choice in an arm, give the result a local name first.

## Where the tags come from

- An entry point's input and a platform operation's answer can supply any choice
  of their types, including choices inside their parts or list items.
- For a choice that comes entirely from within Buttermilk, the program writes
  a value with its tag somewhere. A match arm handles a tag and supplies no
  input value. The [unused-choice check](./effects#unused) reports a choice with
  no source at its declaration.
- A match covers every declared tag, including a tag that has no source. The
  source check applies to the program as a whole.

## Reporter refresh example

`targets/conformance/Reporter/plan_refresh.bm` implements Reporter's refresh
decision. An inconclusive comparison or a comparison for a different base or
head defers the refresh. A merge base equal to the published tip fetches the
delta. A different merge base rebuilds the history.

The `compared` arm compares SHA strings directly with `==` and `!=`. The planner
has no platform dependencies. The conformance tests cover all five routes
through the planner. The generated TypeScript planner also matched Reporter's
TypeScript implementation on 252 input combinations drawn from three distinct
commit SHAs.

## Deferred

- Matching directly on other expressions, including a method call. Bind the result to a name first.
- Binding or testing individual parts in the pattern.
- Matches outside function bodies.
