# Dart

**Status:** Decided

`buttermilk-dart` turns a checked file's IR ([The IR](./ir)) into a Dart
workspace, for a Flutter app or a program on its own. It is a tool of its own,
written in Dart with only its SDK, in `targets/dart`.

```
buttermilk ir points.bm > points.json
(cd targets/dart && dart pub get)
dart targets/dart/bin/buttermilk_dart.dart points.json out
cd out && dart pub get && dart run points_tests
```

It refuses an IR version other than `"0.0.0"`. It writes a workspace of three
packages ([Generated and agent code](./#generated-and-agent-code)), named after
the program ([Package names](#package-names)), here `points.bm`:

| Path | Package | Written |
| ---- | ------- | ------- |
| `pubspec.yaml` | The workspace: the folders `generated`, `tests`, `agent` | Once |
| `generated/` | `points`, a library: `lib/src/` has a file for each `.bm` file, `points.dart` for `points.bm` and `std_lists.dart` for `std.lists`, with `builtin.dart` for the built-in types, `Show` and `BoundaryError`; `lib/points.dart` exports them all | Every run |
| `tests/` | `points_tests`, a program: a recorder for each contract a test reaches, and the runner | Every run |
| `agent/` | `points_agent`: `lib/console_impl.dart` for `Console`, `lib/handle.dart` for `handle`, `bin/main.dart` when the program has `main` | A file only where none is |
| `agent/bin/promises.dart` | The promises' tests, `dart run points_agent:promises` | Every run |

`points` depends on nothing, and never on `points_agent`. A Flutter app depends on
it by path, `points: {path: ../out/generated}`.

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

becomes, with `==`, `hashCode`, `show` and the comparisons left out,

```dart
final class Meters implements Comparable<Meters>, Show {
  final int value;

  const Meters(this.value);

  Meters operator +(Meters other) => Meters((value + other.value).toSigned(32));
}

final class Point implements Show {
  final Meters x;
  final Meters y;

  const Point({required this.x, required this.y});

  Point operator +(Point q) {
    return Point(x: this.x + q.x, y: this.y + q.y);
  }
}

sealed class Shape implements Show {
  const Shape();

  const factory Shape.circle({required Meters radius}) = ShapeCircle;
  const factory Shape.dot() = ShapeDot;
}

final class ShapeCircle extends Shape {
  final Meters radius;

  const ShapeCircle({required this.radius});
}

final class ShapeDot extends Shape {
  const ShapeDot();
}

final Point origin = Point(x: Meters(0), y: Meters(0));
final Shape s = Shape.circle(radius: Meters(5));
```

| #  | Decision |
| -- | -------- |
| 1  | `int` and `long` are both `int`, 64 bits, held in a class, so a `Meters` is never an `int`. `string` is `String`, a list `Names` with `List<Name> items`, a range `Span` with `start` and `end`. A number is written in its type, `Meters(3)` |
| 2  | An extension type, `extension type Meters(int value)`, would cost nothing at run time, but there a `Meters` is an `int`: it could not write itself as Buttermilk does, nor be told from another type as an `any` |
| 3  | Every class is `final` and its fields too, and has `==` and `hashCode` by value. A list copies what it is given and cannot be changed, so no one who kept the original can change a value |
| 4  | A type with choices is a `sealed class` with a class for each choice, `ShapeCircle`, made as `Shape.circle(…)`. When no choice has parts it is an `enum`, `Progress.open`. A `switch` on either must handle every choice |
| 5  | An operation is the class's operator, so `a + b` reads as in Buttermilk. A list's `append` is `appending`, which returns a new list. A type's function is a method, whose first parameter is `this` |
| 6  | A top-level value is a `final`, which Dart computes once, when first read |
| 7  | A contract is an `abstract interface class`, and an entry point takes each one it needs, then its parameters, in order. A type's parts are named, a function's parameters are not, as in most Dart |
| 8  | A name stays as it is in Buttermilk, which is already Dart's case. A keyword such as `default` or `class`, or a name the generated code needs, such as a part `show`, gets `_` after it: `default_`. A local never takes the name of a function or a top-level value, which it would hide |
| 9  | `main` is `main_`: Dart keeps `main` for the function that starts a program, in every library, and it takes only the arguments. `agent/bin/main.dart` has Dart's |
| 10 | A name the target makes starts with `$`, as in other generated Dart: `$checkMinute`. No Buttermilk name does |
| 11 | A `match` on a choice is a `switch` that binds only the parts the arm reads, and one on a comparison is an `if`. A fold is a `for` loop over one variable, the accumulator |
| 12 | `agent/` holds, for each contract, `final class ConsoleImpl`, each operation a placeholder that throws `UnimplementedError`, `Console.print is not written yet`, and, for each entry point, a placeholder for each conversion, `toHandleArg1` and `fromHandleResult`. `bin/main.dart` is filled in but for its conversions |

## Show

`builtin.dart` holds `Show`, which every generated type implements from the IR,
and which writes a value as Buttermilk does: `origin.show()` is `(x = 0, y = 0)`.
`toString` gives the same, since Dart's own says only `Instance of 'Point'`.

## Checking a range at the boundary

A value outside its type's range throws a `BoundaryError`, with the message every
target writes: `half: now.minute: 60 is outside Minute's range 0..<60`. It is a
Dart `Error`, not an `Exception`: the agent's code broke the contract, and an
`Error` is for a bug. An application that must go on can still catch it.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves_test`). IR to Dart is tested
by running it: `make dart`, part of `make check`, for every example in
`targets/conformance`:

1. `buttermilk ir`, then `buttermilk-dart`.
2. `dart analyze`, with strict casts, inference and raw types, reports nothing for
   `generated/`, `tests/` and `agent/`'s placeholders. All the examples are one
   workspace, which Dart analyzes once.
3. `tests`, run, prints exactly what `buttermilk-reference` records, and exits as
   it does. A program in `failures/` stops with its message.
4. For `promises.bm`, the promises' tests pass with
   `testdata/promises/promises/kept/`'s implementation, and report exactly
   `broken.txt` with `broken/`'s.
5. An application that depends on the packages of `points.bm` and `meters.bm`,
   which each declare `Meters` and `main`, runs, and prints a value of each. It
   also adds past the largest `int`, which the reference cannot check, and catches
   a `BoundaryError` from `minutes.bm`.

`buttermilk-dart`'s own tests are in `targets/dart/test`. They use no package,
so that nothing is downloaded. It needs Dart 3.7.

## Overflow

An `int` addition is `(a + b).toSigned(32)`, so `2147483647 + 1` gives
`-2147483648`, as Go, Java, Rust and Swift do. Subtraction, multiplication and
division wrap the same way. A `long` is Dart's own `int`, which wraps at 64 bits.
Division by zero throws a `StateError`.
[Integer overflow](../primitives/integers#overflow)

This holds where Dart's `int` has 64 bits: on phones, on computers and in
WebAssembly. **Compiled to JavaScript, an `int` is a `double`**, exact only to
2⁵³. A `long` past that, or the product of two large `int`s, is wrong there, so a
Flutter web app that needs them is built with `--wasm`. Nothing here is checked on
the web.
[Numbers in Dart](https://dart.dev/resources/language/number-representation)

## Package names

An application may use two programs, and pub refuses two packages of one name, so
each is named after its program, the root `.bm` file's stem. A stem is already
snake case ([Files](../reference/files)), as Dart's packages are. A name Dart
takes gets `_` after it: `switch.bm` is `switch_`.

Two programs that declare the same name are told apart by a prefix, as any two
Dart libraries are: `import 'package:points/points.dart' as points;`.

## Not decided yet

- Checking the emitted declarations against the IR, as TypeScript's, Go's, Java's
  and Rust's gates do ([Targets](./)). For now, Dart is checked by analyzing and
  running.
- `long` in a program compiled to JavaScript.
- A release download of `buttermilk-dart`, as Go's.
