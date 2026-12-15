# Buttermilk development

Buttermilk owns its design notebook (`notebook/`) and its Lean specification (`lean/`).
Follow README.md for setup and verification. `make check` is the full gate.

Decide in the notebook first, then test and specify in Lean, in the order README.md
gives. Language semantics come from Lean: do not decide anything about the language
anywhere else. Keep one construct per module; import a new module from
`lean/Buttermilk.lean` and its tests from `lean/ButtermilkTest.lean`. Use only Lean's
own library; add Mathlib only when a construct needs it.

Write each claim in plain words first. Tests complement proofs; never describe
something tested as proved.

## Commits

Use Conventional Commits: `type(scope): description`, or `type: description` when no
scope is useful, with an imperative description.
