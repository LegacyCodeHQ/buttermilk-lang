# Ranges

A named range type uses `range<Item>`, where `Item` is a declared type
stored as `int` or `long`. The endpoints have that named type. A range stores
its two endpoints. Their meaning is an ascending sequence with step one,
including the start and excluding the end.

```bm
type PageIndex: int
type PageRange: range<PageIndex>

let pages: PageRange = 0..<2
let limit: PageIndex = pages.end
```

The fields `.start` and `.end` give the two endpoints, including for an empty
range. Signed endpoints are allowed. Equal endpoints give an empty range.

Evaluate both endpoints once, from left to right. A reversed pair of literal
endpoints is a checking error. In function bodies with dynamic endpoints,
construction checks the order at runtime. A reversed pair stops the current
execution and reports the operator's source position and both endpoint values.
