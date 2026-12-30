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
int-, long-, and string-backed types, records, choice declarations and constructors,
immutable top-level values, integer and string literals, parameters, local
bindings, field access, direct calls, and primitive addition and subtraction.
Conditionals support integer comparisons and string equality or inequality.
Records may contain supported types. Top-level values compile to private, pure
accessors, so they retain value semantics even for record expressions. Choice
payloads use Blood enum fields in declaration order. Matching borrows the
choice and binds its payload in the selected arm. Choice comparisons use
tags. The generator prefixes types with `Bm` and
functions and variables with `bm_`. Integer operations wrap at the signed
32- or 64-bit boundary. Bounded fields use Blood refinements, which check their
range when constructed. String-backed types hold Blood `str` values. Records and choices
containing strings preserve value semantics through cloning at owning uses.
String literals escape Blood interpolation markers. Ordinary lists use Blood
vectors with value semantics for literals, append, and folds.

A Buttermilk platform becomes a public Blood service. Its operations retain
their parameter order and result types. Calls stay qualified by their service,
and entry points declare the services they use with `needs`. To run the
generated entry point, supply the services as Blood layers. The target supports
operations on its supported types, including operations returning `unit`. It
rejects platform-owned types and operations with promises or assumptions.

Feed the generator checked IR. Lean checks the function contracts before emitting
IR. The Blood library does not emit those contracts or the source tests. Blood
callers must uphold any preconditions on an exported function.

`make blood` and `make check` require
[Blood 0.0.19](https://github.com/anomalyco/blood/releases/tag/v0.0.19) on PATH.
Install it with Blood's installer.

```sh
curl -fsSL https://raw.githubusercontent.com/anomalyco/blood/2d107f137191b2c89b36998034017627a48fbf34/tools/install/install.sh -o /tmp/blood-install.sh
sh /tmp/blood-install.sh --version 0.0.19
export PATH="$HOME/.blood/bin:$PATH"
```

On Linux, Blood also needs Clang 16 or later. The check compares the generated stock, record-default, choice, string, and
platform results with the Lean reference, tests subtraction at the wrapping boundary,
and runs Blood's checker, linter and executable in a temporary package.
