# Java

**Status:** Decided

`buttermilk-java` turns a checked file's IR ([The IR](./ir)) into a Java program.
It is a tool of its own, written in Java 21 and built with Gradle, in
`targets/java`.

```
buttermilk ir points.bm > points.json
cd targets/java && ./gradlew installDist && cd -
targets/java/build/install/buttermilk-java/bin/buttermilk-java points.json > Main.java
java Main.java
```

It refuses an IR version other than `"0.0.0"`, and an IR without `main`, which the
checker never gives: a file without `main` uses nothing it declares
([Unused](../reference/effects#unused)). It writes one file, `Main.java`.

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
final class Main {
  static final Point origin = new Point(new Meters(0), new Meters(0));
  static final Shape s = new Shape.Circle(new Meters(5));
  …
}

record Meters(int value) {
  Meters plus(Meters right) { return new Meters(value + right.value()); }
}

record Point(Meters x, Meters y) {
  Point plus(Point q) {
    final Point p = this;
    return new Point(p.x().plus(q.x()), p.y().plus(q.y()));
  }
}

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
| 5  | Everything else is in one class, `Main`. A top-level value is a `static final` field that states its type, in the IR's order. An operation reads one as `Main.one` |
| 6  | A type made from `int` is a record with one part, `record Meters(int value)`, so a number of that type is `new Meters(3)`. A number of type `int` is bare |
| 7  | `main` is `static ExitCode main(Console console)`, taking each service it needs; `Console` is `interface Console { void print(Object value); }`, and `ExitCode` is `record ExitCode(int value)` |
| 8  | Java's `main(String[] args)` runs it and exits with its code: `System.exit(main(new Stdout()).value())`. Java tells the two apart by their parameters |
| 9  | A value, parameter or part whose name Java takes, or the program does (`console`, `java`, `args`, `toString`, `hashCode`, …), gets `_` after it until it is free: `new_`, `console_`. Buttermilk names have no `_`, so this clashes with nothing |
| 10 | A parameter named `_` becomes `_left` or `_right`: Java allows no method parameter named `_`. Buttermilk names never start with `_` |
| 11 | The program writes Java's own types in full, `java.lang.String`, so a Buttermilk type named `String` hides nothing it needs. A type named `Main`, `Console` or `Stdout` gets `_` after it: `Main_` |

## Printing

Normal mode prints each value as Java does, with `System.out.println`: `3`,
`Point[x=Meters[value=0], y=Meters[value=0]]`, `Circle[radius=Meters[value=5]]`,
`Dot[]`. Targets differ here on purpose ([Targets](./)): each prints as its
language does.

## Test mode

`buttermilk-java --test` writes the same program with another console, which
prints each value as the reference does: `3`, `(x = 0, y = 0)`,
`circle(radius = 5)`, `dot`. It exists only so the check can compare Java with the
reference; users never use it.

The two modes differ only after one line, `// The console main is given.`, which
comes last: the class `Stdout`. Both modes' `Stdout` print to standard output;
test mode's adds a `show` method, written from the IR's types. Java's `main` stays
first, in `Main`, so `java Main.java` runs it, and is the same in both.

## How it is checked

Buttermilk to IR is proved in Lean (`lower_preserves`). IR to Java is tested by
running it: `make java`, part of `make check`, for every example in
`targets/conformance/examples`:

1. `buttermilk ir`, then `buttermilk-java` in both modes.
2. The two programs are the same before the console.
3. `javac -Xlint:all -Werror` accepts both: a warning fails the check.
4. Test mode prints exactly what `buttermilk-reference` prints, and exits with the
   same code.
5. Normal mode prints what `targets/java/expected/<example>.out` holds, written
   once and reviewed, and exits with the reference's code.

## The tool

- **Java 21**, a long-term support release, and among the most used in
  production. CI installs it with `actions/setup-java`.
- **Gradle**, with the Kotlin DSL (`build.gradle.kts`) and the wrapper
  (`gradlew`) committed, so nobody needs Gradle installed.
- **Jackson** reads the IR; **JUnit 5** runs `buttermilk-java`'s own tests.

## Not decided yet

- Overflow: left to Java for now, whose `int` wraps ([Integers](../primitives/integers#overflow)).
