# Rust

**Status:** Decided

`buttermilk-rust` turns a checked file's IR ([The IR](./ir)) into a Cargo
workspace. It is a tool of its own, written in Rust with only the standard
library, in `targets/rust`.

```
buttermilk ir points.bm > points.json
cargo run --manifest-path targets/rust/Cargo.toml -- points.json out
cd out && cargo run -p tests
```

It refuses an IR version other than `"0.0.0"`. It writes a workspace of three
crates ([Generated and agent code](./#generated-and-agent-code)):

| Path | Crate | Written |
| ---- | ----- | ------- |
| `Cargo.toml` | The workspace: `generated`, `tests`, `agent` | Once |
| `generated/` | `generated`, a library: a module for each `.bm` file, `points.rs` for `points.bm` and `std_lists.rs` for `std.lists`, with `builtin.rs` for the built-in types, `Show` and `BoundaryError`; `lib.rs` exports them all | Every run |
| `tests/` | `tests`, a binary: a recorder for each contract a test reaches, and the runner | Every run |
| `agent/` | `agent`, a library with a binary when the program has `main`: `src/console_impl.rs` for `Console`, `src/handle.rs` for `handle`, `src/main.rs`, `src/lib.rs` | A file only where none is |
| `agent/tests/promises.rs` | The promises' tests, `cargo test -p agent` | Every run |

`generated` depends on nothing, and nothing depends on `agent`. An application
of the agent's own, a GUI for example, depends on `generated` by path,
`generated = { path = "../out/generated" }`, and calls its entry points.

## What it becomes

```bm
type Meters: int
op Meters: +

type Point: (x: Meters, y: Meters)
op Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)

type Shape: circle(radius: Meters) | dot

let origin: Point = (x = 0, y = 0)
let s: Shape = circle(radius = 5)
```

becomes

```rust
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Meters(pub i32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Point {
    pub x: Meters,
    pub y: Meters,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Shape {
    Circle { radius: Meters },
    Dot,
}

impl std::ops::Add for Meters {
    type Output = Meters;

    fn add(self, right: Meters) -> Meters {
        Meters(self.0.wrapping_add(right.0))
    }
}

impl std::ops::Add for Point {
    type Output = Point;

    fn add(self, q: Point) -> Point {
        let p = self;
        Point { x: p.x.clone() + q.x.clone(), y: p.y.clone() + q.y.clone() }
    }
}

pub static ORIGIN: std::sync::LazyLock<Point> = std::sync::LazyLock::new(|| Point { x: Meters(0), y: Meters(0) });
pub static S: std::sync::LazyLock<Shape> = std::sync::LazyLock::new(|| Shape::Circle { radius: Meters(5) });
```

| #  | Decision |
| -- | -------- |
| 1  | `int` is `i32` and `long` is `i64`, held in a tuple struct, `struct Meters(pub i32)`, so a `Meters` is never an `i32`. `string` is `String`, a list `struct Names(pub Vec<Name>)`, a range `struct Span { start, end }`. A number is written in its type, `Meters(3)` |
| 2  | Every type derives `Clone, Debug, PartialEq, Eq, Hash`; one stored as a primitive also `PartialOrd, Ord`, for the comparisons. None is `Copy`: a value is read with `.clone()`, so the generated code owns every value it uses and never shares one it could change |
| 3  | A type with parts is a struct with public fields; a type with choices an `enum` with a struct variant for each choice, `Shape::Circle { radius }`, or a unit one, `Shape::Dot`. A part whose type contains the type that holds it, directly or through other parts, is a `Box`: `step(rest: Path)` holds `rest: Box<Path>`. A list is already on the heap |
| 4  | An operation is the `std::ops` trait for it: `Add`, `Sub`, `Mul`, `Div`, so `a + b` reads as in Buttermilk. A defined one names its left parameter from `self`. A list's `append` is a method that returns a new list. A type's function is a method that takes its value as `self` |
| 5  | A top-level value is a `pub static` behind `std::sync::LazyLock`, in upper snake case, `ORIGIN`: Rust computes a `const` only from `const fn`s, and a value is computed once, when first read |
| 6  | A contract is a trait, `pub trait Console { fn print(&mut self, value: &dyn Show); }`. Each operation takes `&mut self`, so an implementation may keep state without a `RefCell`; one with a result is a query, `fn current(&mut self, path: Path) -> Shown`, one without a command. `any` is `&dyn Show`, and since `Show` is `Any`, an implementation can downcast it. A parameter is owned, so an implementation can keep it |
| 7  | An entry point is a `pub fn` that takes each contract it needs as `&mut dyn Console`, then its parameters: `pub fn main(console: &mut dyn Console) -> ExitCode`. A trait object, not a generic: an application picks an implementation at run time, one for each operating system say, keeps it as a `Box<dyn Notifications>`, and passes `&mut *it`; the generated code stays one copy, not one per implementation |
| 8  | A value, a function, a parameter or a part is in snake case, `startPoint` as `start_point`; a tag is a variant in camel case, `notStarted` as `NotStarted`. A name Rust takes, a keyword such as `type`, `match`, `fn`, `self`, `ref` or `move`, or one the program already gave in the same namespace, gets `_` after it until it is free: `type_`, `move_`. Buttermilk names have no `_`, so this clashes with nothing. A local never takes a function's name, which it would hide |
| 9  | A type or contract keeps its name, unless the generated code needs it: a prelude name (`String`, `Vec`, `Box`, `Option`, …), `Show`, `BoundaryError`, or an implementation's or recorder's, `ConsoleImpl`, gets `_` after it: `Box_` |
| 10 | `agent/` is the agent's crate. Each contract gets an implementation, `pub struct ConsoleImpl;`, made by `agent::new_console_impl()`, the one constructor `main` and the promises' tests use, so a stateful implementation can change its fields freely. Each operation is a placeholder that panics: `Console.print is not written yet`. Each other entry point gets a module with a placeholder for each conversion, `to_handle_arg1` and `from_handle_result`. `agent/src/main.rs` is filled in but for its conversions: it calls `generated::main` with each implementation and `to_arguments(std::env::args().skip(1).collect())`, and exits with `from_exit_code` of what it returns |
| 11 | `match` on a choice is Rust's `match` on the value, binding only the parts the arm reads: `Shown::Showing { outcome: _m1_outcome }`. A match on a comparison is an `if`. A fold keeps its accumulator in one `let mut` and binds each item and each step's value once. A name the target makes starts with `_`, which no Buttermilk name does |
| 12 | `generated/` allows the clippy lints whose cause is the program's own naming or shape, each listed in `lib.rs`: `upper_case_acronyms` (a type `ID`), `wrong_self_convention` (a method `isLive` taking its value), `should_implement_trait`, `new_ret_no_self`, `suspicious_arithmetic_impl` (an operation's body is the program's), `too_many_arguments`, `large_enum_variant`, `enum_variant_names`, `if_same_then_else` and `eq_op` |

## Show

`builtin.rs` holds the trait `Show`, which every generated type implements
from the IR, and which writes a value as Buttermilk does: `ORIGIN.show()` is
`(x = 0, y = 0)`, text is quoted with Buttermilk's escapes. Each type's
`Display` uses it, so `format!("{p}")` gives the same. Rust's own `Debug`
gives `Point { x: Meters(0), y: Meters(0) }`.

`tests/src/main.rs` names what `generated` declares by its crate,
`generated::Meters`, and keeps each test's values in a function of its own in
`mod values`, so no name of the runner meets one of the program's. A recorder,
`ConsoleRecorder`, prints each call; one for a contract with queries looks the
answer up in the test's answers, by the call's text.

## Checking a range at the boundary

A value outside its type's range panics with a `BoundaryError`, through
`std::panic::panic_any`, with the message every target writes:
`half: now.minute: 60 is outside Minute's range 0..<60`. It is not a `Result`:
the value is wrong because the agent's code broke the contract, which in Rust is
a bug, and a bug panics, as an index out of bounds does. A `Result` would also
change an entry point's signature with every range added deep inside a type.
An application that must survive the agent's bug catches it,
`std::panic::catch_unwind`, and reads `payload.downcast_ref::<BoundaryError>()`.
`generated::report_boundary_errors()`, which `agent/src/main.rs` and the runner
call first, makes the panic print its message, as Go's does.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves_test`). IR to Rust is tested
by running it: `make rust`, part of `make check`, for every example in
`targets/conformance/examples` and `targets/conformance/Reporter`:

1. `buttermilk ir`, then `buttermilk-rust`.
2. `cargo build`, with `RUSTFLAGS=-Dwarnings`, accepts `generated`, `tests` and
   `agent`'s placeholders, and so does `cargo clippy` where it is installed. A
   warning fails the check.
3. `tests`, run, prints exactly what `buttermilk-reference` records, and exits as
   it does.
4. For `promises.bm`, `agent/tests/promises.rs` passes with
   `targets/rust/testdata/promises/promises/kept/`'s implementation, and reports
   exactly `broken.txt` with `broken/`'s.

The promises' tests are a test target without libtest's harness, declared in
`agent/Cargo.toml`, so `cargo test -p agent` prints the report and nothing else.
With nothing promised, the file says so and passes. `buttermilk-rust`'s own tests
are in `targets/rust/src/tests.rs`, run by `cargo test`. Every crate is edition
2024 and needs Rust 1.88.

## Overflow

An `int` addition uses `i32::wrapping_add`, so `2147483647 + 1` gives
`-2147483648`, as Go and Java do, in a debug build too, where Rust's own `+`
would panic. Subtraction, multiplication and division wrap the same way:
`-2147483648 / -1` is `-2147483648`.
[Integer overflow](../primitives/integers#overflow)

## Exact integer addition

Rust emits `Meters(self.0.wrapping_add(right.0))` on two `i32` fields. It uses
signed 32-bit two's complement arithmetic, which is the exact sum when it fits.
[`i32::wrapping_add`](https://doc.rust-lang.org/std/primitive.i32.html#method.wrapping_add)

Rust documents `wrapping_add` as addition that wraps around at the boundary of
the type: the result is the one `i32` that differs from the mathematical sum by
a multiple of 2³². The Lean proof (`Buttermilk/RustIntAddition.lean`) states
two things of that model. On every pair of operands, it gives the same result
as the signed 32-bit word addition the Go and Java proofs use, so the three
targets wrap alike on overflow (`rust_wrapping_add_iff`). When both operands
and their sum fit in signed 32 bits, it gives the integer result primitive
`int` addition computes in the IR (`primitive_rust_add_preserved`).

The shared conformance example exercises both signed limits and cancellation in
emitted programs.

## Not decided yet

- The crates' names: `generated`, `tests` and `agent` until Buttermilk has
  namespaces. Two programs in one application need a rename on the dependency,
  `points = { package = "generated", path = "…" }`, and Cargo refuses two path
  packages of one name in one build.
- A release download of `buttermilk-rust`, as Go's.
