# Go

**Status:** Decided

`buttermilk-go` turns a checked file's IR ([The IR](./ir)) into a Go program. It is
a tool of its own, written in Go with only the standard library, in `targets/go`.

```
buttermilk ir points.bm > points.json
go run ./targets/go points.json > points.go
go run points.go
```

It refuses an IR version other than `"0.0.0"`, and an IR without `main`, which the
checker never gives: a file without `main` uses nothing it declares
([Unused](../reference/effects#unused)).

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
type ShapeCircle struct{ Radius Meters }
func (ShapeCircle) isShape() {}
type ShapeDot struct{}
func (ShapeDot) isShape() {}

func (a Meters) Plus(b Meters) Meters { return a + b }

func (p Point) Plus(q Point) Point {
	return Point{X: p.X.Plus(q.X), Y: p.Y.Plus(q.Y)}
}

var origin Point = Point{X: 0, Y: 0}
var s Shape = ShapeCircle{Radius: 5}
```

| # | Decision |
| - | -------- |
| 1 | `int` is `int32`, Java's `int`: `type Meters int32` |
| 2 | A type with parts is a struct, its parts capitalised so Go exports them: `X`, `Y` |
| 3 | A type with choices is a sealed interface, with a struct for each choice: `ShapeCircle`, `ShapeDot` |
| 4 | Every operation is a method, `Plus` or `Minus`; a defined one takes the left parameter as its receiver |
| 5 | A top-level value is a package-level `var`, in the IR's order. Go has no `const` for a struct; values do not change because nothing assigns them again, and the checker accepts nothing that would |
| 6 | Each `var` states its type, so a number is written bare, `3`, and Go gives it the type its place needs. Before a method it is converted: `Meters(3).Plus(a)`, since a bare number has no methods |
| 7 | `main` is `func main_(console Console) ExitCode`, taking each service it needs; `Console` is `interface{ Print(value any) }`, and `Unit` is no result |
| 8 | Go's `main` runs it and exits with its code: `os.Exit(int(main_(stdout{})))` |
| 9 | A value or parameter whose name Go takes, or the program does (`main`, `main_`, `console`, `fmt`, `os`, `show`, …), gets `_` after it until it is free: `new_`, `console_`, `main__`. Buttermilk names have no `_`, so this clashes with nothing |
| 10 | A parameter named `_` stays `_`, which Go allows twice |

## Printing

Normal mode prints each value as Go does, with `fmt.Println`: `3`, `{0 0}`, `{5}`,
`{}`. Targets differ here on purpose ([Targets](./)): each prints as its language
does. A format of Buttermilk's own would need a language feature, not decided.

## Test mode

`buttermilk-go --test` writes the same program with another console, which prints
each value as the reference does: `3`, `(x = 0, y = 0)`, `circle(radius = 5)`,
`dot`. It exists only so the check can compare Go with the reference; users never
use it.

The two modes differ only after one line, `// The console main is given.`: the
console, and Go's `main`. Test mode adds a `show` function, written from the IR's
types.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves`). IR to Go is tested by
running it: `make go`, part of `make check`, for every example in
`targets/conformance/examples`:

1. `buttermilk ir`, then `buttermilk-go` in both modes.
2. The two programs are the same before the console.
3. `go vet` accepts both.
4. Test mode prints exactly what `buttermilk-reference` prints, and exits with the
   same code.
5. Normal mode prints what `targets/go/expected/<example>.out` holds, written once
   and reviewed, and exits with the reference's code.

`buttermilk-go`'s own tests are in `targets/go/main_test.go`, run by `go test`.
`targets/go/go.mod` gives the Go version, `go 1.27`, and CI installs that one.

## Not decided yet

- Overflow: a sum is Go's `int32`, which wraps; the examples stay within range.
- A type named like a choice's struct: `type ShapeCircle: …` next to
  `type Shape: circle(…)` would clash with Go's `ShapeCircle`.
- A part named `plus` or `minus` on a type with that operation: Go allows no field
  and method of the same name.
