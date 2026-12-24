# Match

**Status:** Matches in function bodies are checked and lowered to IR. The Lean
IR runner and the TypeScript, Go, and Java targets can run selected arms from
IR. Lean also has a pure source evaluator for matches, with a proof that
successful evaluation follows the source rules.

A match chooses a value by looking at the tag of a [value with choices](./types#types-with-choices). An arm starts with one or more tags. Inside the arm, ordinary dot access reads the parts declared by the selected tag.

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
| MA1 | The value after `match` is a name in scope, or [parts it leads to](#matching-on-a-part), and its type has choices. |
| MA2 | Each tag of that type appears exactly once across the arms. An arm can list several tags separated by a vertical bar. |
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

## Sharing an arm across tags

Use `|` between tags that have the same body:

```bm
type Phase: draft | pending | rejected | approved
type ReviewAvailability: available | unavailable

entry fn reviewAvailability(phase: Phase): ReviewAvailability {
  return match phase {
    draft | rejected | approved => unavailable
    pending => available
  }
}
```

The reader expands a group into one ordinary arm for each tag, sharing the
body as written. It checks that body in each tag's scope. A part it reads
must be available whenever any of the grouped tags is selected. A repeated,
unknown, or missing tag gets the usual exhaustive match diagnostic.
Only the selected arm runs, so a platform call in a shared body runs once
when any of its tags matches. The formatter keeps the grouped spelling.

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

- Matching directly on a call or another expression. Bind it to a name first.
- Binding or testing individual parts in the pattern.
- Matches outside function bodies.
