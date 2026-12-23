# Swift

**Status:** Decided

`buttermilk-swift` turns a checked file's IR ([The IR](./ir)) into a Swift
package. It is a tool of its own, written in Swift with only the standard library
and Foundation, in `targets/swift`.

```
buttermilk ir points.bm > points.json
swift run --package-path targets/swift buttermilk-swift points.json out
cd out && swift run PointsTests
```

It refuses an IR version other than `"0.0.0"`. It writes one package
([Generated and agent code](./#generated-and-agent-code)), whose modules are named
after the program ([Module names](#module-names)), here `points.bm`:

| Path | Module | Written |
| ---- | ------ | ------- |
| `Package.swift` | The package, `points`: the modules below | Once |
| `generated/` | `Points`, a library: a file for each `.bm` file, `points.swift` for `points.bm` and `std_lists.swift` for `std.lists`, with `builtin.swift` for the built-in types and `Show` | Every run |
| `tests/` | `PointsTests`, an executable: a recorder for each contract a test reaches, and the runner | Every run |
| `agent/src/` | `PointsAgent`, a library: `ConsoleImpl.swift` for `Console`, `Handle.swift` for `handle` | A file only where none is |
| `agent/main/` | `PointsMain`, an executable, when the program has `main` | Only where none is |
| `agent/promises/` | `PointsPromises`, an executable: the promises' tests | Every run |

`Points` depends on nothing, and never on `PointsAgent`. An application of the
agent's own, an iOS or Mac app for example, adds the package by path and imports
`Points`.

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

becomes, `show` left out,

```swift
public struct Meters: Hashable, Comparable, Sendable, Show {
    public var value: Int32

    public init(_ value: Int32) {
        self.value = value
    }

    public static func < (left: Meters, right: Meters) -> Bool {
        left.value < right.value
    }
}

public struct Point: Hashable, Sendable, Show {
    public var x: Meters
    public var y: Meters

    public init(x: Meters, y: Meters) {
        self.x = x
        self.y = y
    }
}

public enum Shape: Hashable, Sendable, Show {
    case circle(radius: Meters)
    case dot
}

extension Meters {
    public static func + (left: Meters, right: Meters) -> Meters {
        Meters(left.value &+ right.value)
    }
}

extension Point {
    public static func + (p: Point, q: Point) -> Point {
        return Point(x: p.x + q.x, y: p.y + q.y)
    }
}

public let origin: Point = Point(x: Meters(0), y: Meters(0))
public let s: Shape = Shape.circle(radius: Meters(5))
```

| #  | Decision |
| -- | -------- |
| 1  | `int` is `Int32` and `long` is `Int64`, held in a struct, so a `Meters` is never an `Int32`. `string` is `String`, a list `struct Names { var items: [Name] }`, a range `struct Span { start, end }`. A number is written in its type, `Meters(3)` |
| 2  | Every type is a value type, `Hashable` and `Sendable`; one stored as a primitive is also `Comparable`. The parts are `var`: changing a copy never changes another value |
| 3  | Text is compared by its Unicode scalars, not as Swift's `String` is, which holds `é` written as one scalar equal to `e` and an accent. Buttermilk and the other targets hold them different, so a type stored as `string` writes its own `==`, `<` and `hash(into:)` |
| 4  | A type with choices is an `enum`, each part a labelled associated value. A choice whose parts contain the type itself, directly or through other parts, is an `indirect case`. Buttermilk requires a choice that ends such a type (T9), so a struct needs nothing |
| 5  | An operation is a `static func` for its operator, so `a + b` reads as in Buttermilk. A list's `append` is `appending`, which returns a new list, as Swift names what does not mutate. A type's function is a method, whose first parameter is `self` |
| 6  | A top-level value is a `public let`, which Swift computes once, when first read |
| 7  | A contract is a protocol for classes, `public protocol Console: AnyObject`, so an implementation may keep state and a caller sees it. `any` is `any Show` |
| 8  | An entry point is a `public func` that takes each contract it needs as `any Console`, then its parameters: `main(console: ConsoleImpl())` |
| 9  | Each parameter's label is its name in Buttermilk, `later(a: day, b: today)`; one named `_` has no label |
| 10 | A name stays as it is in Buttermilk, which is already Swift's case. A name Swift takes, a keyword such as `default` or `self`, or one the generated code needs, such as a part `show`, gets `_` after it until it is free: `default_`. Buttermilk names have no `_`, so this clashes with nothing. A local never takes the name of a function or a top-level value, which it would hide |
| 11 | A `match` on a choice is a `switch` that binds only the parts the arm reads. A match on a comparison is an `if`. A fold is a `for` loop over one `var`, the accumulator, which each step assigns: Swift has no blocks with a value, and the variable is out of reach of everything but the loop |
| 12 | `agent/` holds, for each contract, `public final class ConsoleImpl`, each operation a placeholder that stops with `Console.print is not written yet`, and, for each entry point, a placeholder for each conversion, `toHandleArg1` and `fromHandleResult`. `agent/main/main.swift` is filled in but for its conversions |

## Show

`builtin.swift` holds the protocol `Show`, which every generated type conforms to
from the IR, and which writes a value as Buttermilk does: `origin.show()` is
`(x = 0, y = 0)`. `"\(origin)"` stays Swift's own,
`Point(x: Points.Meters(value: 0), …)`: conforming to `CustomStringConvertible`
would take the name `description` from the program.

## Checking a range at the boundary

A value outside its type's range stops the program with `fatalError` and the
message every target writes:
`BoundaryError: half: now.minute: 60 is outside Minute's range 0..<60`. The value
is wrong because the agent's code broke the contract, which in Swift is a
programmer's error, and Swift stops for one, as for an index out of bounds.
`throws` would change an entry point's signature with every range added deep
inside a type. Swift cannot catch it, unlike the other targets' errors, so an
application checks what its user types before it makes the value.

Division by zero, a reversed range and a platform call with no answer stop the
same way. The process ends by a signal, `SIGTRAP` or `SIGILL`, not an exit code.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves_test`). IR to Swift is tested
by running it: `make swift`, part of `make check`, for every example in
`targets/conformance`:

1. `buttermilk ir`, then `buttermilk-swift`.
2. `swift build`, with every warning an error, accepts `generated/`, `tests/` and
   `agent/`'s placeholders. All the examples are built as one package, which
   builds them at the same time.
3. `tests`, run, prints exactly what `buttermilk-reference` records, and exits as
   it does. A program in `failures/` stops with its message.
4. For `promises.bm`, built from the `Package.swift` it was written with, the
   promises' tests pass with `testdata/promises/promises/kept/`'s implementation,
   and report exactly `broken.txt` with `broken/`'s.
5. An application that depends on the packages of `points.bm` and `meters.bm`,
   which each declare `Meters` and `main`, builds and prints a value of each.
6. A value outside its range stops `minutes.bm` with its message, and text that
   Swift would hold equal stays different.

`buttermilk-swift`'s own tests are in `targets/swift/Tests`, run by `swift test`.
It needs Swift 6.0.

The promises' tests cannot go on after an implementation that stops the program:
they end there, with its message.

## Overflow

An `int` addition uses `&+`, so `2147483647 + 1` gives `-2147483648`, as Go, Java
and Rust do, where Swift's own `+` would stop. Subtraction, multiplication and
division wrap the same way: `-2147483648 / -1` is `-2147483648`.
[Integer overflow](../primitives/integers#overflow)

## Module names

Swift refuses two modules of one name in one build, so each is named after its
program, the root `.bm` file's stem, in upper camel case: `long_values.bm` is
`LongValues`. Two programs then work in one application, which writes
`Points.Meters` and `Meters_.Meters`.

A module named as a type it declares cannot be named in front of that type:
`Money.Money` looks inside the type. So a module whose name the program gives a
type, or that Swift takes, gets `_` after it: `money.bm`, which declares `Money`,
is `Money_`, as its class is in Java. The others follow the program's own name:
`MoneyTests`, `MoneyAgent`.

`Package.swift` is written once, so the agent can add a dependency. When the
program gains a `main` later, `buttermilk-swift` says to add `PointsMain`.

## Not decided yet

- Checking the emitted declarations against the IR, as the other four targets'
  gates do ([Targets](./)). For now, Swift is checked by building and running.
- A Lean proof that relates `&+` to the IR's addition, as Rust's has.
- A release download of `buttermilk-swift`, as Go's.
