# Java

**Status:** Decided

`buttermilk-java` turns a checked file's IR ([The IR](./ir)) into a Java program.
It is a tool of its own, written in Java 21 and built with Gradle, in
`targets/java`.

```
buttermilk ir points.bm > points.json
cd targets/java && ./gradlew installDist && cd -
targets/java/build/install/buttermilk-java/bin/buttermilk-java points.json src
javac -d classes src/*.java && java -cp classes Main
```

It refuses an IR version other than `"0.0.0"`, and an IR without `main`, which the
checker never gives: a file without `main` uses nothing it declares
([Unused](../reference/effects#unused)). It writes a file for each type into a directory, as Java has it: `Main.java`,
`Meters.java`, `Console.java`, `Show.java`. An agent
writes each contract's implementation in its own file ([Contracts](../reference/contracts)).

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
// Main.java
final class Main {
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
| 5  | Values and `main` are in one class, `Main`; each type, contract and `Show` is in a file of its own, named after it, so an implementation can use them. A top-level value is a `static final` field that states its type, in the IR's order. An operation reads one as `Main.one` |
| 6  | A type made from `int` is a record with one part, `record Meters(int value)`, so a number of that type is `new Meters(3)`. A number of type `int` is bare |
| 7  | `main` is `static ExitCode main(Console console)`, taking each contract it needs, named in lower case. A contract is an interface, `interface Console { void print(java.lang.Object value); }`: `any` is `java.lang.Object`. `ExitCode` is `record ExitCode(int value)` |
| 8  | Java's `main(String[] args)` runs it with each contract's implementation, named `ConsoleImpl`, and exits with its code: `System.exit(main(new ConsoleImpl()).value())`. Java tells the two apart by their parameters |
| 9  | A value, parameter or part whose name Java takes, or the program does (a contract's parameter such as `console`, `java`, `args`, `toString`, `hashCode`, …), gets `_` after it until it is free: `new_`, `console_`. Buttermilk names have no `_`, so this clashes with nothing |
| 10 | A parameter named `_` becomes `_left` or `_right`: Java allows no method parameter named `_`. Buttermilk names never start with `_` |
| 11 | The program writes Java's own types in full, `java.lang.String`, so a Buttermilk type named `String` hides nothing it needs. A type or contract named `Main` or `Show`, or a type named like an implementation, `ConsoleImpl`, gets `_` after it: `Main_` |

## Show

`Show.java` holds `Show`, written from the IR's types, which writes a value as
Buttermilk does: `Show.show(p)` is `(x = 0, y = 0)`. An implementation may use it.
Java's own printing gives `Point[x=Meters[value=0], y=Meters[value=0]]`.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves`). IR to Java is tested by
running it: `make java`, part of `make check`, for every example in
`targets/conformance/examples`:

1. `buttermilk ir`, then `buttermilk-java`.
2. `javac -Xlint:all -Werror` compiles the files with the check's own
   implementations, in `targets/java/check/`, which record each call:
   `Console.print(3)`. A warning fails the check.
3. Run, with `exit N` added at the end, it is exactly what `buttermilk-reference`
   records.

## The tool

- **Java 21**, a long-term support release, and among the most used in
  production. CI installs it with `actions/setup-java`.
- **Gradle**, with the Kotlin DSL (`build.gradle.kts`) and the wrapper
  (`gradlew`) committed, so nobody needs Gradle installed.
- **Jackson** reads the IR; **JUnit 5** runs `buttermilk-java`'s own tests.

## Not decided yet

- A file for a type that was removed is not removed: the generator writes files, and
  never deletes one, since it cannot tell its own from an agent's. Tracked in
  `KNOWN_ISSUES.md` at the root of the repository.

- Overflow: left to Java for now, whose `int` wraps ([Integers](../primitives/integers#overflow)).
