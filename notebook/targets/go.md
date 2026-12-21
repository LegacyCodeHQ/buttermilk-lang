# Go

**Status:** Decided

`buttermilk-go` turns a checked file's IR ([The IR](./ir)) into a Go program. It is
a tool of its own, written in Go with only the standard library, in `targets/go`.

```
buttermilk ir points.bm > points.json
go run ./targets/go points.json out
cd out && go run ./tests
```

It refuses an IR version other than `"0.0.0"`. It writes `generated/`, package
`generated`, a file for each `.bm` file of the program, `points.go` for `points.bm`
and `std_lists.go` for `std.lists`, with `builtin.go` for the built-in types and
`Show`; one package, so no file imports another, and `tests/run.go`, package `main`, on every run, and
`agent/`, package `main`, a file only where none is ([Generated and agent code](./#generated-and-agent-code)). `agent/` imports
`generated/` from the module `go.mod` names; with no `go.mod`, it writes one, once,
named after the program: `module points`.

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

```go
type Meters int32

type Point struct {
	X Meters
	Y Meters
}

type Shape interface{ isShape() }
type Shape_Circle struct{ Radius Meters }
func (Shape_Circle) isShape() {}
type Shape_Dot struct{}
func (Shape_Dot) isShape() {}

func (a Meters) Plus(b Meters) Meters { return a + b }

func (p Point) Plus(q Point) Point {
	return Point{X: p.X.Plus(q.X), Y: p.Y.Plus(q.Y)}
}

var origin Point = Point{X: 0, Y: 0}
var s Shape = Shape_Circle{Radius: 5}
```

| # | Decision |
| - | -------- |
| 1 | `int` is `int32`: `type Meters int32` |
| 2 | A type with parts is a struct, its parts capitalised so Go exports them: `X`, `Y`. A part named `plus` or `minus` becomes `Plus_` or `Minus_`, since Go allows no field named like a method |
| 3 | A type with choices is a sealed interface, with a struct for each choice: `Shape_Circle`, `Shape_Dot`. A Buttermilk type name has no `_`, so a choice's struct never clashes with a declared type, even `ShapeCircle` |
| 4 | Every operation is a method, `Plus` or `Minus`; a defined one takes the left parameter as its receiver |
| 5 | A top-level value is a package-level `var`, in the IR's order. Go has no `const` for a struct; values do not change because nothing assigns them again, and the checker accepts nothing that would |
| 6 | Each `var` states its type, so a number is written bare, `3`, and Go gives it the type its place needs. Before a method it is converted: `Meters(3).Plus(a)`, since a bare number has no methods |
| 7 | An entry point is exported, `main` as `func Main(console Console) ExitCode`, taking each contract it needs, named in lower case, then its parameters. A contract is an interface, `type Console interface{ Print(value any) }`, its operations exported, and `unit` is no result |
| 8 | Each entry point gets a file in `agent/`, with a placeholder for each conversion to or from a platform type. `agent/main.go` is filled in, but for its conversions: Go's own `func main()` calls `generated.Main` with each contract's implementation, named `ConsoleImpl`, and the process's arguments, and exits with what it returns: `os.Exit(fromExitCode(generated.Main(newConsoleImpl(), toArguments(os.Args[1:]))))`. Each implementation starts as a placeholder that panics: `Console.print is not written yet`, with `newConsoleImpl()`, the one constructor `main` and the promises' tests use, so a stateful implementation can return a pointer. A type named like an implementation, an entry point (`Main`) or `Show` gets `_` after it |
| 9 | A parameter or a value a function declares whose name Go takes, or the program does (`main`, a contract's parameter such as `console`, `fmt`, `strings`, `show`, …), gets `_` after it until it is free: `new_`, `console_`, `main_`. Buttermilk names have no `_`, so this clashes with nothing |
| 10 | A parameter named `_` stays `_`, which Go allows twice |

## Show

`tests/run.go` holds a recorder for each contract, `ConsoleRecorder`, and runs
each test ([Tests](../reference/tests)). It is another package, so
`generated/` exports each top-level value and each function that is no entry
point: `one` is `One`, `twice` is `Twice`. One whose exported name a type, a
contract, an entry point or `Show` already takes gets `_` after it: a value `log`
beside the contract `Log` is `Log_`. `generated/` also has
`show`, exported as `Show`, written from the IR's types, which writes a value
as Buttermilk does: `show(p)` is `(x = 0, y = 0)`. An implementation may use it.
Go's own printing gives `{0 0}`.

`tests/run.go` names what `generated/` declares as `generated.Meters`, and keeps
each test's values in a method of its own, so no name of the runner meets one of
the program's.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves_test`). IR to Go is tested by
running it: `make go`, part of `make check`, for every example in
`targets/conformance/examples` and `targets/conformance/Reporter`:

1. `buttermilk ir`, then `buttermilk-go`.
2. `go vet` accepts `generated/`, `tests/` and `agent/`'s placeholders.
3. `tests/`, run, prints exactly what `buttermilk-reference` records, and exits as
   it does.

`buttermilk-go`'s own tests are in `targets/go/main_test.go`, run by `go test`.
`targets/go/go.mod` gives the Go version, `go 1.27`, and CI installs that one.

## Overflow

An `int` addition uses Go's `int32` addition. It wraps at the signed 32-bit
boundary, so `2147483647 + 1` gives `-2147483648`.
[Integer overflow](../primitives/integers#overflow)

## Exact integer addition

Go emits `a + b` on a type backed by `int32`. The operation uses signed 32-bit arithmetic.
[Go specification](https://go.dev/ref/spec#Integer_overflow)

The Lean proof connects this arithmetic to primitive `int` addition in the IR
when both operands and their sum fit in signed 32 bits. The shared conformance
example exercises both signed limits and cancellation in emitted programs.

## Checking the emitted lease match

The target gate compares the generated lease module with a reference rendering
of its type switch in Lean. The same arm model is used for TypeScript and the
IR proof. Go matches the concrete choice type, reads fields from that case's
bound value, and records the calls in the model's order.

The proof observes Go's signed words as integers. It assumes a lease built
from the declared choices and a print operation that returns normally. The
conformance runner also executes the emitted code and checks its return and
calls.

### Checking other emitted matches

The Go gate finds supported pure functions in checked IR and renders a
reference declaration for each. Supported bodies use local bindings, field
reads, nested matches, text equality, signed long comparisons, and returns
of a reference, field, or tag without parts. The gate requires coverage of
both Reporter's `liveLease` and `compareHistory`.

The checker parses the generated Go file, finds the function declaration,
and compares its tokens with the reference. It ignores comments and spacing
while respecting Go's semicolon insertion. The gate also compiles and runs
the generated programs.
