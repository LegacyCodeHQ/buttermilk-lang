# Java

**Status:** Decided

`buttermilk-java` turns a checked file's IR ([The IR](./ir)) into a Java program.
It is a tool of its own, written in Java 21 and built with Gradle, in
`targets/java`.

```
buttermilk ir points.bm > points.json
cd targets/java && ./gradlew installDist && cd -
targets/java/build/install/buttermilk-java/bin/buttermilk-java points.json out
javac -d classes out/generated/*.java out/tests/*.java && java -cp classes tests.TestRunner
```

It refuses an IR version other than `"0.0.0"`. It writes `generated/`, a file for each
type, as Java has it, and a class for each `.bm` file's values and functions,
`Points.java` for `points.bm`, `Money_.java` for `money.bm`, whose type `Money`
keeps its name: `Points.java`, `Meters.java`, `Console.java`, `Show.java`,
on every run; `tests/TestRunner.java`, also on every run, a recorder for each
contract, `ConsoleRecorder`, and a runner for each test
([Tests](../reference/tests)); and `agent/`, a file only where none is: a
placeholder for each contract's implementation and each entry point, `Main.java`
for `main` ([Generated and agent code](./#generated-and-agent-code)). Each folder
is a package named after it: `generated/` is `package generated`, its types,
contracts, each file class's values and functions and `Show.show` public; `agent/` starts as
`package agent`, importing `generated.*`.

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

```java
// Points.java
final class Points {
  static final Point origin = new Point(new Meters(0), new Meters(0));
  static final Shape s = new Shape.Circle(new Meters(5));
  …
}

// Meters.java
record Meters(int value) {
  Meters plus(Meters right) { return new Meters(value + right.value()); }
}

// Point.java
record Point(Meters x, Meters y) {
  Point plus(Point q) {
    final Point p = this;
    return new Point(p.x().plus(q.x()), p.y().plus(q.y()));
  }
}

// Shape.java
sealed interface Shape {
  record Circle(Meters radius) implements Shape {}
  record Dot() implements Shape {}
}
```

| #  | Decision |
| -- | -------- |
| 1  | `int` is Java's `int`, 32 bits, which wraps |
| 2  | A type with parts is a `record`; a part is read with its accessor, `p.x()` |
| 3  | A type with choices is a `sealed interface`, with a record for each choice nested in it: `Shape.Circle`, `Shape.Dot`. A choice whose record would take the name of a type gets `_` after it, `Length.Meters_`: inside the interface, the nested record would hide that type |
| 4  | Every operation is a method, `plus` or `minus`, on its left type. A defined one names its left parameter from `this`: `final Point p = this;`. A part named `plus` does not clash: its accessor takes no argument |
| 5  | Values and functions, entry points included, are in their file's class, `Points`, and named by it, `Geometry.twice(…)`, from another file's; each type, contract and `Show` is in a file of its own, named after it, so an implementation can use them. What another package uses, `tests` or `agent`, is `public`: values, functions and operations. A top-level value is a `public static final` field that states its type, in the IR's order. An operation reads one as `Points.one` |
| 6  | A type made from `int` is a record with one part, `record Meters(int value)`, so a number of that type is `new Meters(3)`. A number of type `int` is bare |
| 7  | `main` is `static ExitCode main(Console console)`, taking each contract it needs, named in lower case, then its parameter if it has one. A contract is an interface, `interface Console { void print(java.lang.Object value); }`: `any` is `java.lang.Object`. `ExitCode`, the program's own, is `record ExitCode(int value)` |
| 8  | Each entry point gets a class in `agent/`, `Main.java` for `main`, with a placeholder for each conversion to or from a platform type. `Main.java` is filled in, but for its conversions: it calls `Program.main` with each contract's implementation, named `ConsoleImpl`, and the process's arguments, and exits with what it returns: `System.exit(fromExitCode(Program.main(new ConsoleImpl(), toArguments(args))))`. Each implementation starts as a placeholder that throws: `Console.print is not written yet` |
| 9  | A value, parameter or part whose name Java takes, or the program does (a contract's parameter such as `console`, `java`, `args`, `toString`, `hashCode`, …), gets `_` after it until it is free: `new_`, `console_`. Buttermilk names have no `_`, so this clashes with nothing |
| 10 | A parameter named `_` becomes `_left` or `_right`: Java allows no method parameter named `_`. Buttermilk names never start with `_` |
| 11 | The program writes Java's own types in full, `java.lang.String`, so a Buttermilk type named `String` hides nothing it needs. A type or contract named `Show`, like an entry point's class (`Main`, `Handle`), or like an implementation, `ConsoleImpl`, gets `_` after it: `Main_`. A file's class named like any of these, or like a type or contract, gets the `_` instead, and the type keeps its name: `Money_` |

## Show

`Show.java` holds `Show`, written from the IR's types, which writes a value as
Buttermilk does: `Show.show(p)` is `(x = 0, y = 0)`. An implementation may use it.
Java's own printing gives `Point[x=Meters[value=0], y=Meters[value=0]]`.

`tests/TestRunner.java` names what `generated/` declares by its package,
`generated.Meters`, and keeps each test's values in a method of its own, so no
name of the runner meets one of the program's.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves_test`). IR to Java is tested by
running it: `make java`, part of `make check`, for every example in
`targets/conformance/examples` and `targets/conformance/Reporter`:

1. `buttermilk ir`, then `buttermilk-java`.
2. `javac -Xlint:all -Werror` compiles `generated/` with `tests/`, and
   `generated/` with `agent/`'s placeholders. A warning fails the check.
3. `tests.TestRunner`, run, prints exactly what `buttermilk-reference` records, and
   exits as it does.

## The tool

- **Java 21**, a long-term support release, and among the most used in
  production. CI installs it with `actions/setup-java`.
- **Gradle**, with the Kotlin DSL (`build.gradle.kts`) and the wrapper
  (`gradlew`) committed, so nobody needs Gradle installed.
- **Jackson** reads the IR; **JUnit 5** runs `buttermilk-java`'s own tests.

## Overflow

An `int` addition uses Java's `int` addition. It wraps at the signed 32-bit
boundary, so `2147483647 + 1` gives `-2147483648`.
[Integer overflow](../primitives/integers#overflow)

## Exact integer addition

Java emits `value + right.value()` on two `int` fields. The operation uses signed 32-bit arithmetic.
[Java Language Specification §15.18.2](https://docs.oracle.com/en/java/javase/21/docs/specs/jls/jls-15.html#jls-15.18.2)

The Lean proof connects this arithmetic to primitive `int` addition in the IR
when both operands and their sum fit in signed 32 bits. The shared conformance
example exercises both signed limits and cancellation in emitted programs.

## Checking the emitted lease match

The target gate compares the generated lease switch and its record, choice,
and console declarations with Lean reference files for the fixture. A switch
case selects the declared record type and reads the fields through that
record's accessors. The shared match proof relates those calls and the result
to Buttermilk IR, observing Java's `long` values as signed integers.

The check assumes well-formed lease records and a print operation that returns
normally. The Java conformance runner also executes the generated program.

### Checking other emitted matches

The Java gate uses the shared IR reference renderer for supported pure
matches. It parses the generated and reference methods with the Java
compiler and compares their trees in the compiler's normalized rendering.
The gate requires Reporter's `liveLease` and `compareHistory`.

## Not decided yet

- Package names: they come from the folders, `generated` and `agent`, until
  Buttermilk has namespaces, which will decide them.
