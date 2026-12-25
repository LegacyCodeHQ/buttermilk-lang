# The IR

**Status:** Decided

The intermediate representation is where the language ends and its targets begin
([Targets](./)). `buttermilk` reads and checks a file and lowers it to the IR; each
target is a separate tool that turns the IR into its language.

## Decisions

| #  | Decision |
| -- | -------- |
| 1  | Our own IR, defined in Lean, close to Buttermilk: a domain model keeps its nominal types, parts, choices, operations and needs |
| 2  | Written as JSON, which every language reads |
| 3  | Everything explicit: every value carries its type, every name says what it refers to (a top-level value, a value a function declares, or a parameter of a function or an operation), and every `+` says whose operation it is and whether it is the primitive's own |
| 4  | Versioned: the file says `"version": "0.0.0"`, and a target refuses a version it does not know. It was `"-50"` until the IR recorded its source |
| 5  | Buttermilk's names, exactly: each target renames what clashes in its own language |
| 6  | Source positions on declarations and steps, so a target can point back to the `.bm` line. Generated code with no source position uses line and column zero. |
| 7  | Top-level values in dependency order, each after what it uses |
| 8  | Every operation is in the IR: a defined one with its result, a short-form one marked as the primitive's own; the target writes it as a function, a method or inline |
| 9  | Contracts are declared with their name and operations, each operation with its parameters, `{ "name", "type" }`, and what it returns |
| 10 | Two meanings, one theorem: `Runs` for Buttermilk, `RunsIR` for the IR, and lowering keeps one equal to the other |
| 11 | `buttermilk ir <file>` writes the IR; each target is its own tool in its own language, in `targets/<name>` of this repository |
| 12 | The IR records its source file's name, without its directory, such as `"source": "points.bm"`, so a target can name what it writes after it, such as Go's package. The same file gives the same IR from any directory |
| 13 | `functions` holds every function the file declares, with `entry`, its parameters, needs, steps and what it returns. `main` is one of them, the entry point named `main`; there is no field of its own. The IR's shape changes with the language |
| 14 | `tests` holds each test: its name, its `steps`, shaped as a function's, and its `call` to an entry point. Targets write nothing for it; the check runs it ([Tests](../reference/tests)) |
| 14 | A platform type is a type with `"platform": "in"`, `"out"` or `"in out"` |

An `append` expression needs an immutable append helper for its concrete list
type. The JSON emitter adds one primitive `append` operation descriptor per list type
used this way. This descriptor tells targets to emit the helper. It does not
grant an operation in source.

## The format

`buttermilk ir meters.bm` writes JSON; `targets/ir.schema.json` describes it, and
`make conformance` checks every example's IR against it.

```
buttermilk ir meters.bm > meters.json
```

```json
{
  "version": "0.0.0",
  "source": "meters.bm",
  "types": [{ "name": "Meters", "at": { "line": 1, "column": 6 }, "stored": "int" }],
  "operations": [{ "type": "Meters", "op": "+", "at": { "line": 2, "column": 12 }, "primitive": true }],
  "contracts": [],
  "values": [
    { "name": "a", "type": "Meters", "at": { "line": 3, "column": 5 },
      "value": { "number": 1, "type": "Meters" } },
    { "name": "b", "type": "Meters", "at": { "line": 4, "column": 5 },
      "value": { "call": "+", "kind": "primitive", "type": "Meters",
                 "left": { "ref": "a", "kind": "value", "type": "Meters" },
                 "right": { "number": 2, "type": "Meters" } } }
  ],
  "functions": [],
  "tests": []
}
```

| A value | Is |
| ------- | -- |
| `{ "number", "type" }` | A signed 32-bit integer |
| `{ "long", "type" }` | A signed 64-bit integer as decimal text |
| `{ "double", "type" }` | The unsigned IEEE 754 binary64 bit pattern as decimal text, so JSON readers preserve all bits |
| `{ "text", "type" }` | Text of that type, its escapes read |
| `{ "parts", "type" }` | Named parts, each `{ "name", "value" }` |
| `{ "tag", "parts", "type" }` | A tag of a type with choices, with its parts |
| `{ "ref", "kind", "type" }` | A name: `kind` is `value`, `local` or `param` |
| `{ "part", "of", "type" }` | A part of a value |
| `{ "call", "kind", "type", "left", "right" }` | `+` or `-`: `kind` is `primitive` or `defined` |
| `{ "apply", "arguments", "type" }` | A call of a function, one value for each parameter |

A step of a function is `{ "let", "type", "at", "value" }` or
`{ "contract", "operation", "at", "arguments" }`, one value for each parameter.

A match step has `{ "let", "type", "at", "match", "arms" }`. Each arm holds
`{ "tag", "steps", "result" }`. The runner reads the subject's tag, runs the
selected arm's steps in a local scope, and binds its result for the following
steps. Calls from the selected arm precede calls in the following steps. The
Lean runner and the TypeScript, Go, and Java targets support this IR form.
The lowering pass supports matches in function bodies. It preserves the arm
selected by each tag and uses the selected arm's result and calls.

In a function body, lowering stores each operand's value before moving to the
next operand when a nested match can introduce steps. Each arm keeps its own
steps, and only the arm's result is visible afterward.

For an `if`, lowering saves the left and right operands in order, then uses a
`{ "compare", "type", "left", "right" }` expression as the subject of a
selection. Its tag says whether the comparison holds, and the selection
runs the corresponding branch. The comparison tests exact text equality or
signed integer order. This choice lives in the IR. Buttermilk source
uses predicates only in control expressions.

The reference runner, `buttermilk-reference`, lowers a file and runs each of its
IR's tests with the Lean evaluator, `runTestsIR`, which is proved sound against
`RunsTestIR`.

## Field access in both directions

**Status** Decided. If a base expression has a value, a lowered path
returns a result exactly when projecting the same path from that value
returns it. This includes nested record fields, choice payloads, list
counts and first elements. A missing field or the first element of an
empty list cannot acquire a value during lowering.

`Buttermilk.IR.lowerParts_iff` combines the forward and reverse proofs
with deterministic evaluation of the base. This concerns the IR
evaluation relation. Generated target implementations need separate checks.

## In Lean

The IR, `lower`, and `RunsTestIR` are in
[`lean/Buttermilk/IR.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/IR.lean).
For the match-free fragment, a test that records something in the source
semantics records the same from the IR.

<<< lean:lean/Buttermilk/IR.lean#lower-preserves

The proof shows that every step of running the source has a matching step in the
IR (`evaluates_lower`), and that the IR runs only one way (`runsTestIR_det`). With
`valid_tests_run` ([`main`](../reference/effects#in-lean)), every test of a valid
file records something, or stops at a call no answer gives (X4).

For a pure match, `compute_match_evaluates` proves that the lowered expression
gives the source result when lowering preserves the subject and the selected
arm's values. `compute_match_runs` proves that the selected compiled arm's
platform calls and result become the calls and result of the lowered match.

The source execution rules record calls as each value is evaluated. A product,
list, function argument list, or binary expression finishes each operand before
the next operand starts. A match adds the selected arm's calls at the point
where its value is needed. The whole-program proof compares these ordered
source calls and the source result with the calls and result of the emitted IR.
The body preservation theorem composes the rules for nested expressions. It
preserves a temporary holding an operand's result while later operands run.
The program proof establishes the corresponding result for global values,
called functions, and defined operations by induction on dependency depth.

For a successful finite source test in a checked program, the IR test records
the same result and the same platform calls in the same order. This applies to
function bodies with matches and conditionals, including branches that make
platform calls. Conditional lowering preserves the two operand evaluations
before the selected branch and keeps each branch's local bindings within it.

<<< lean:lean/Buttermilk/MatchLower.lean#checked-lower-source-preserves

## Not decided yet

- How the version goes up after `0.0.0`. Until Buttermilk is released publicly it
  stays `0.0.0`: the IR's shape changes with the language, and the examples, the
  schema and every target change with it, in one repository.

## Rebuilding records

Decided. Constructing a record retains exactly the names, order and results
of the lowered field expressions. Given correctness for the field expressions,
the surrounding constructor preserves and reflects their results. This is
also how Buttermilk updates a record. Rebuilding it with one replacement
changes that field and preserves every other lookup, including missing
fields. The original fields must have distinct names. The claim concerns
the Lean IR evaluator and does not cover generated target code.

## Calls and effectful choices

Decided. Given the resolved function and evaluated arguments, a lowered
call returns exactly what the function body returns with those bindings.
For an effectful match, only the selected arm can contribute calls before
the continuation. A conditional selects that arm by comparing the two
evaluated operands. In either case the trace is the arm's calls followed
by the continuation's calls. These claims concern the Lean IR relations,
including failed lookups, and make no claim about native target code.

## Signed subtraction

Decided. For primitive non-long subtraction with signed 32-bit inputs
and difference, the Go int32 word, Rust wrapping_sub and TypeScript
Number subtraction all give the IR integer. Rust and Go also agree
when the difference overflows. TypeScript can retain that wider result,
so the three-way claim requires the bound. This proves the arithmetic
models, with generated source checked separately by target tests.
