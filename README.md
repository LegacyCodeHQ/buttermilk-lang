# Buttermilk

The Buttermilk language: its design notebook and its Lean specification.

## Setup

Use Lean selected by `lean/lean-toolchain` (install [elan](https://github.com/leanprover/elan))
and Node 22 for the notebook.

```bash
npm install
make setup-hooks
make check
```

`make check` builds the notebook, then builds the Lean specification and runs its
tests, including one that fails if anything assumes an axiom beyond Lean's three
standard ones (`propext`, `Classical.choice`, `Quot.sound`). `make setup-hooks`
runs it before every commit. `make notebook-dev` serves the notebook locally.

From `lean/`:

```bash
lake exe buttermilk ast path/to/file     # the AST, or the reading error that stops it
lake exe buttermilk check path/to/file   # nothing if valid; else every T1 and T3 error
lake exe buttermilk fmt path/to/file     # rewrite the file in the canonical layout
```

Each exits with 0 on success and with 1 on any failure (an error in the file, a
file that cannot be opened, or wrong arguments), with the reason on stderr, as
rustc, clang, gcc and tsc do. Reading stops at the first reading error; `check`
then reports every rule error at once.

## Layout

| Path        | Holds                                                         |
| ----------- | ------------------------------------------------------------- |
| `notebook/` | The design notebook: concepts, decisions and the reference    |
| `lean/`     | The specification (`Buttermilk/`) and its tests (`ButtermilkTest/`) |

## Changing the language

| Step                 | Where                                                     | Done when                                        |
| -------------------- | --------------------------------------------------------- | ------------------------------------------------ |
| 1. Decide            | The notebook: the concept, the rule's ID and why          | The page says what is true, and what is deferred |
| 2. Test              | `lean/ButtermilkTest/`: cases the rule accepts and refuses | `lake test` fails for the right reason           |
| 3. Specify and prove | `lean/Buttermilk/`: the definition and its theorems        | The test passes and the existing theorems hold   |
| 4. Check             | `make check`                                              | It passes                                        |
