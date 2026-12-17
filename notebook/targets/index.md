# Targets

**Status:** Decided

Buttermilk runs by becoming another language. The language's own toolchain ends
at a checked intermediate representation, the IR; each target is a separate tool
that turns the IR into its language.

## Decided so far

- **Our own IR**, defined in Lean, rather than another language's: Dafny was
  considered, as a later target behind the IR rather than in its place.
- **The IR stays close to Buttermilk.** Buttermilk is a domain modelling language,
  so the IR keeps the model: nominal types, types with parts, types with choices,
  operations, and what each function needs. Lower-level IRs (LLVM, WebAssembly)
  throw that away, and each target needs it to write idiomatic code:

| Buttermilk          | TypeScript       | Go                      | Java                         | Rust (later)       |
| ------------------- | ---------------- | ----------------------- | ---------------------------- | ------------------ |
| `type Meters: int`   | branded type     | `type Meters int32`     | `record Meters(int value)`   | `struct Meters(i32)` |
| `type Body: string`  | branded type     | `type Body string`      | `record Body(String value)`  | `struct Body(String)` |
| parts               | object type      | `struct`                | `record`                     | `struct`           |
| choices             | tagged union     | interface + structs     | `sealed interface` + records | `enum`             |
| `contract Console`  | an interface     | an interface            | an interface                 | a trait            |
| `needs { Console }` | a parameter      | an interface parameter  | an interface parameter       | a trait parameter  |

- **Targets of different paradigms:** TypeScript, Go and Java, then Rust.
  If the model comes out idiomatic in each, it holds.
- **Platforms diverge on purpose.** Each target writes what is idiomatic in its
  language: Go prints a `Point` as `{3 7}`, TypeScript as `{ x: 3, y: 7 }`. Where
  a platform has to differ, the difference is information about the language, not
  something to hide.
- **Logic is generated; contracts are implemented.** A target writes everything
  written in Buttermilk, rewritten on every run. An agent writes each contract's
  implementation, `ConsoleImpl`, in its own file, which the generator never
  touches ([Contracts](../reference/contracts)).
- **One recording underneath.** Each target also writes `show`, which writes a
  value in Buttermilk's format. The check compiles each target with
  implementations that record every call, `Console.print((x = 3, y = 7))`, and
  compares the recording with the Lean reference's.
- **Order:** design the IR ([The IR](./ir)); move TypeScript onto it with the same
  output; then add Go, then Java ([Java](./java)).

The architecture, current and desired, is drawn in Strata (project Buttermilk,
group Transpiler toolchain).
