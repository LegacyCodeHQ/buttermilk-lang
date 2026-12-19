# Iteration with an accumulator

A `for` expression walks a value of a named list or range type and produces a value.

```bm
type PageIndex: int
type PageRange: range<PageIndex>
type PageCount: int
op PageCount: +

fn countPages(pages: PageRange, initial: PageCount): PageCount {
  return for page in pages with count = initial {
    count + 1
  }
}
```

- **FO0**. A `for` expression can appear inside a function body.
- **FO1**. The collection has a named list or range type. A list visits its
  elements in order. A range visits the integers from its inclusive start to
  its exclusive end in ascending order. The item binding has the declared
  element or endpoint type.
- **FO2**. The item and accumulator have distinct names. The initial expression and the final expression of the body have the
  loop's result type. Evaluate the collection and then the initial expression
  once, before the first iteration.
- **FO3**. The item and accumulator are fresh immutable bindings on each
  iteration. The first iteration gets the initial value. Each subsequent
  iteration gets the previous iteration's result. An empty collection yields
  the initial value. The loop's result is the final accumulator.
- **FO4**. A body can have local steps. Platform calls follow the surrounding
  function's rules. The item and accumulator are in scope only in the body.

A plain effect-only `for` and early exit are deferred until a port needs them.
