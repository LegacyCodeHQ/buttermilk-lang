# Buttermilk development

The Buttermilk language: its design notebook, its Lean specification, and the
tree-sitter grammar that follows it.

## License

Buttermilk's source code, documentation and artwork are available under the
[Apache License, Version 2.0](../LICENSE). Third-party components retain their own
licenses. The grammar includes [Tree-sitter's MIT license](../tree-sitter-buttermilk/LICENSE.tree-sitter)
for the bundled C headers. The VSIX ships licenses for its bundled grammar and
WebAssembly runtime, and the CLI archive ships Lean's license and third-party
notices. The Gradle Wrapper scripts carry their upstream notices, and the
wrapper JAR includes its license in `META-INF/LICENSE`.

## Setup

Use Lean selected by `lean/lean-toolchain` (install [elan](https://github.com/leanprover/elan))
and Node 22 for the notebook. Install [Blood 0.0.19](../targets/blood/README.md)
and put `blood` on PATH for the full gate.

```bash
npm install
make setup-hooks
make check
```

`make check` is the full gate in CI and can also run locally. It builds the
notebook, checks the Lean specification and its axioms, compares the grammar
with the Lean reader, and runs every target and editor check.

Lean builds first; then the checks that share nothing run at the same time, one
for every four processors (`scripts/check.sh`). A check's output is shown only when
it fails, and the others still run. `make check CHECK_JOBS=1` runs one at a time.

`make setup-hooks` installs the pre-commit hook. It always checks the staged
diff for whitespace errors and uses staged paths to select local checks.
A notebook page also gets the formatting check, which reads its `bm` examples;
other Markdown files get the whitespace check alone. Lean changes run the Lean and
model tests. Example or IR schema changes run formatting and IR conformance
checks. Grammar changes run the tree-sitter corpus against the generated parser.
Target changes run that target's unit tests, or the single end-to-end case for
Blood. Notebook tooling and editor changes run their respective checks.
The selected commands read the worktree. CI runs the complete matrix on the
committed files, including generated code compilation and the Lean reader
comparison. `make notebook-dev` serves the notebook locally.

From `lean/`:

```bash
lake exe buttermilk ast path/to/file     # the AST, or the reading error that stops it
lake exe buttermilk check path/to/file   # check types, function contracts and test answers
lake exe buttermilk ir path/to/file      # emit IR only after those checks pass
lake exe buttermilk fmt path/to/file     # rewrite the file in the canonical layout
lake exe buttermilk lsp                  # the language server, for editors
```

Each exits with 0 on success and with 1 on any failure (an error in the file, a
file that cannot be opened, or wrong arguments), with the reason on stderr, as
rustc, clang, gcc and tsc do. Reading stops at the first reading error; `check`
then reports every rule error at once.

## Layout

A monorepo. `lean/` is the language; every other project follows it, and
`make check` fails when one does not. `lean/` is a Lake project; the rest are npm
workspaces, each with its own `package.json`, dependencies and scripts, installed
together by `npm install` at the root. Problems left open on purpose are listed in
[`KNOWN_ISSUES.md`](../KNOWN_ISSUES.md).

| Path                      | Project                | Holds                                                          |
| ------------------------- | ---------------------- | -------------------------------------------------------------- |
| `lean/`                   | Lake                   | The specification (`Buttermilk/`), its tests (`ButtermilkTest/`), and the `buttermilk` command |
| `notebook/`               | `buttermilk-notebook`  | The design notebook: concepts, decisions and the reference     |
| `tree-sitter-buttermilk/` | `@legacycodehq/tree-sitter-buttermilk` | The tree-sitter grammar for `.bm` files, its corpus (`test/corpus/`), and the check that it reads what Lean reads (`conform.mjs`) |
| `editors/vscode/`         | `buttermilk`           | The Cursor and VS Code extension: coloring from the grammar, and the rest from `buttermilk lsp` |
| `editors/zed/`            | Zed extension          | Coloring in Zed from the grammar, pinned to a commit (`make editors` reports drift), and `buttermilk lsp` for everything else |
| `targets/conformance/`    | `buttermilk-conformance` | General examples in `examples/`, Reporter ports and comparisons in `Reporter/`, and the IR schema check |
| `targets/typescript/`     | `buttermilk-typescript` | `buttermilk-ts`, the TypeScript target, and the check that what it writes type-checks and runs as the Lean reference says |
| `targets/go/`             | Go module              | `buttermilk-go`, the Go target, and the check that what it writes passes `go vet` and runs as the Lean reference says (`check.sh`) |
| `targets/java/`           | Gradle project         | `buttermilk-java`, the Java target, and the check that what it writes passes `javac -Xlint:all -Werror` and runs as the Lean reference says (`check.sh`). Needs Java 21 |
| `targets/rust/`           | Cargo crate            | `buttermilk-rust`, the Rust target, and the check that what it writes passes `cargo build` and `cargo clippy` with warnings as errors and runs as the Lean reference says (`check.sh`). Needs Rust 1.88 |
| `targets/swift/`          | Swift package          | `buttermilk-swift`, the Swift target, and the check that what it writes passes `swift build` with warnings as errors and runs as the Lean reference says (`check.sh`). Needs Swift 6.0 |
| `targets/dart/`           | Dart package           | `buttermilk-dart`, the Dart target, and the check that `dart analyze` reports nothing for what it writes and it runs as the Lean reference says (`check.sh`). Needs Dart 3.7, or Flutter with it |

From the root, `npm run <script> -w <project>` runs one project's script, and
`make` runs them together:

| Target             | Runs                                                        |
| ------------------ | ----------------------------------------------------------- |
| `make lean`        | `lake build` and `lake test`                                |
| `make notebook`    | The notebook's build, which warns on a `bm` example the grammar does not read yet |
| `make tree-sitter` | The grammar's corpus and queries, then a drift report: where the grammar and `buttermilk ast` differ. Drift does not fail it |
| `make tree-sitter-strict` | The same, failing on any drift                    |
| `make conformance` | The IR of every example, against `targets/ir.schema.json`   |
| `make format`      | That every `.bm` file and every `bm` block in the notebook is in the layout `buttermilk fmt` writes |
| `make typescript`  | `buttermilk-ts`'s tests, then every example through it with the recording implementations in `targets/typescript/check/`, against the reference |
| `make go`          | `buttermilk-go`'s tests, then every example through it with the recording implementations in `targets/go/testdata/`, against the reference |
| `make java`        | `buttermilk-java`'s tests, then every example through it with the recording implementations in `targets/java/check/`, against the reference |
| `make rust`        | `buttermilk-rust`'s tests, then every example through it with the recording implementations it writes in `tests/`, against the reference |
| `make swift`       | `buttermilk-swift`'s tests, then every example through it with the recording implementations it writes in `tests/`, against the reference |
| `make dart`        | `buttermilk-dart`'s tests, then every example through it with the recording implementations it writes in `tests/`, against the reference |
| `make blood`       | Compiles and runs generated Blood and compares its stock result with the Lean reference |
| `make editors`     | The extension's tests; `npm run vscode:package` builds `editors/vscode/dist/buttermilk.vsix` |
| `make check`       | All of them                                                 |

## Target downloads

Download a TypeScript, Go, or Java generator from the [GitHub Releases page](https://github.com/LegacyCodeHQ/buttermilk-lang/releases).
See the [target installation guide](../targets/INSTALL.md) for runtime requirements
and commands. The `buttermilk-targets/v<version>` tag builds and publishes these
downloads together. A manual run builds the packages for inspection.

## Homebrew releases

Install the CLI and language server with `brew install legacycodehq/tap/buttermilk`.
After publishing a CLI release from `buttermilk/v<version>`, push a separate
`homebrew-buttermilk/v<version>` tag. The Homebrew workflow reads the published
release and commits the formula update directly to `LegacyCodeHQ/homebrew-tap`'s
`trunk` branch. A manual workflow run previews the formula diff for a published
version without pushing to the tap.

Set the `HOMEBREW_TAP_TOKEN` Actions secret in this repository, as in
`clarity-cli`. Use a fine-grained GitHub token scoped to `LegacyCodeHQ/homebrew-tap`
with read and write access to Contents. An organization secret with that access
can also be made available to this repository.

## Changing the language

| Step                 | Where                                                     | Done when                                        |
| -------------------- | --------------------------------------------------------- | ------------------------------------------------ |
| 1. Decide            | The notebook: the concept, the rule's ID and why          | The page says what is true, and what is deferred |
| 2. Test              | `lean/ButtermilkTest/`: cases the rule accepts and refuses | `lake test` fails for the right reason           |
| 3. Specify and prove | `lean/Buttermilk/`: the definition and its theorems        | The test passes and the existing theorems hold   |
| 4. Follow in the grammar | `tree-sitter-buttermilk/`: the rule, corpus examples, and the construct in `conform.mjs`. It may come later, in its own commit: until then `make check` reports the drift | `make tree-sitter-strict` passes |
| 5. Check             | `make check`                                              | It passes                                        |
