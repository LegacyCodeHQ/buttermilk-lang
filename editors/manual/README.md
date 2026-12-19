# Files for testing the editors by hand

Each file shows editor features at once, to check in Zed and VS Code after a
change (notebook: reference/editors, reference/plugins).

- `clauses.bm`: clause coloring (`requires`, `ensures`, `result`, `<=`, `!=`,
  `+`, `-`), the ✓ marks on proved checks, and one expected error: `cap` proves
  only an upper bound, so `removeOne(cap(5))` cannot meet `stock - 1 >= 0` (K4),
  and the clause it breaks is marked too.
