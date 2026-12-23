# Experimental Blood generator

From the repository root, use Node 22 or later and Lean's checked IR.

```sh
make blood
lean/.lake/build/bin/buttermilk ir targets/blood/example.bm | node targets/blood/generate.mjs
```

The generator writes Blood declarations to stdout. Include them in a Blood
package and supply your own main. The example exports `bm_run() -> BmCount`.
Its result has a public `value` field containing 42.

This experimental target accepts single-file programs with unrestricted
int-backed types, integer literals, parameters, local bindings, direct calls and
primitive subtraction. It prefixes types with `Bm` and functions and variables
with `bm_`. Subtraction wraps at the signed 32-bit boundary.

Feed the generator checked IR. Lean checks the function contracts before emitting
IR. The Blood library does not emit those contracts or the source tests. Blood
callers must uphold any preconditions on an exported function.

`make blood` checks generated source and rejection cases without a Blood SDK.
With [Blood 0.0.19](https://github.com/anomalyco/blood/releases/tag/v0.0.19)
on PATH, run the following to compare the generated `stock.bm` result with the
Lean reference and test subtraction at the wrapping boundary. The check also
runs Blood's checker, linter and executable in a temporary package.

```sh
node targets/blood/check.mjs lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference --run
```
