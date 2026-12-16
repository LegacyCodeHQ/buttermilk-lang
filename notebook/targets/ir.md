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
| 3  | Everything explicit: every value carries its type, every name says what it refers to (a top-level value, a local of `main`, or a parameter), and every `+` says whose operation it is and whether it is the primitive's own |
| 4  | Versioned: the file says `"version": "-50"`, and a target refuses a version it does not know |
| 5  | Buttermilk's names, exactly: each target renames what clashes in its own language |
| 6  | Source positions on every declaration and step, so a target can point back to the `.bm` line |
| 7  | Top-level values in dependency order, each after what it uses |
| 8  | Every operation is in the IR: a defined one with its result, a short-form one marked as the primitive's own; the target writes it as a function, a method or inline |
| 9  | Services are declared with their name and operations, even the built-in `Console` |
| 10 | Two meanings, one theorem: `Runs` for Buttermilk, `RunsIR` for the IR, and lowering keeps one equal to the other |
| 11 | `buttermilk ir <file>` writes the IR; each target is its own tool in its own language, in `targets/<name>` of this repository |

## In Lean

The IR, `lower`, and `RunsIR` are in
[`lean/Buttermilk/IR.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/IR.lean).
The theorem: for a valid file, running its `main` and running its IR's `main` print
the same lines and exit with the same code.

<<< lean:lean/Buttermilk/IR.lean#lower-preserves

The proof shows that every step of running the source has a matching step in the
IR (`evaluates_lower`), and that the IR runs only one way (`runsStepsIR_det`); with
`valid_runs`, the two runs are the same.
