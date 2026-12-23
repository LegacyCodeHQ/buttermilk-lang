.PHONY: help lean notebook notebook-dev tree-sitter tree-sitter-strict conformance format typescript go java rust swift dart blood editors pre-commit-test check setup-hooks

# Each JavaScript project is an npm workspace (package.json lists them) with its own
# scripts; these targets run them, and `check` runs every project's checks.

help:
	@echo "lean notebook notebook-dev tree-sitter tree-sitter-strict conformance format typescript go java rust swift dart blood editors pre-commit-test check setup-hooks"

# Builds the specification and runs its tests; fails if a proof does not hold.
# The Reporter proofs must also run when only their included source changes.
lean:
	cd lean && lake build && lake test
	cd lean && lake env lean ButtermilkTest/ReporterLiveLease.lean
	cd lean && lake env lean ButtermilkTest/ReporterPauseGate.lean
	cd lean && lake env lean ButtermilkTest/ReporterInstallationAccess.lean

.PHONY: model-check
model-check: lean
	cd lean && lake build buttermilk buttermilk-reference
	bash scripts/check-models.sh

notebook:
	npm run notebook:build

notebook-dev:
	npm run notebook:dev

# Generates the tree-sitter grammar and runs its corpus, which must pass, then
# reports drift: where the grammar and `buttermilk ast` differ. Drift does not fail
# it, so the language can move ahead of the grammar; an example in the repository
# that Lean does not read does.
tree-sitter:
	cd lean && lake build buttermilk buttermilk-shape
	npm run tree-sitter:check

# The same, failing on any drift: to show that the grammar has caught up.
tree-sitter-strict:
	cd lean && lake build buttermilk buttermilk-shape
	npm run tree-sitter:check-strict

# Checks that the IR of every conformance example matches
# targets/ir.schema.json.
conformance:
	cd lean && lake build buttermilk
	npm run conformance:check
	for f in std/*.bm; do lean/.lake/build/bin/buttermilk check "$$f" || exit 1; done

# Writes every conformance example as TypeScript; `tsc --strict`
# checks it with the check's own implementation of each contract, which records each
# call, and it must record the calls the Lean evaluator running `main` records
# (`buttermilk-reference`).
typescript:
	cd lean && lake build buttermilk buttermilk-reference buttermilk-lease-match-check
	npm run typescript:check

# Writes every conformance example as Go; `go vet` checks it
# with the check's own implementation of each contract, which records each call, and
# it must record the calls `buttermilk-reference` records.
go:
	cd lean && lake build buttermilk buttermilk-reference buttermilk-lease-match-check
	targets/go/check.sh lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

# Writes every conformance example as Java; `javac -Xlint:all
# -Werror` checks it with the check's own implementation of each contract, which
# records each call, and it must record the calls `buttermilk-reference` records.
# Needs Java 21.
java:
	cd lean && lake build buttermilk buttermilk-reference buttermilk-lease-match-check
	targets/java/check.sh lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

# Writes every conformance example as Rust; `cargo build` with every warning an
# error, and `cargo clippy` where it is installed, checks it with the check's own
# implementation of each contract, which records each call, and it must record
# the calls `buttermilk-reference` records.
rust:
	cd lean && lake build buttermilk buttermilk-reference
	targets/rust/check.sh lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

# Writes every conformance example as Dart; `dart analyze` checks it, and run with the
# check's own implementation of each contract, which records each call, it must
# record the calls `buttermilk-reference` records. Needs Dart 3.7; downloads nothing.
dart:
	cd lean && lake build buttermilk buttermilk-reference
	targets/dart/check.sh lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

# Writes every conformance example as Swift; `swift build` with every warning an
# error checks it with the check's own implementation of each contract, which
# records each call, and it must record the calls `buttermilk-reference` records.
# Needs Swift 6.0.
swift:
	cd lean && lake build buttermilk buttermilk-reference
	targets/swift/check.sh lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

# Tests the Cursor and VS Code extension: its coloring, and its errors and
# formatting against the real `buttermilk` command. Tests `buttermilk lsp` as an
# editor sees it. Checks the Zed extension's queries, and reports drift in the
# grammar it pins.
editors:
	cd lean && lake build buttermilk
	npm run vscode:test
	node --test editors/lsp.test.mjs
	node editors/zed/check.mjs

# Checks that every `.bm` file and every `bm` block in the notebook is in the layout
# `buttermilk fmt` writes; it names each one that is not.
format:
	cd lean && lake build buttermilk
	node scripts/check-format.mjs lean/.lake/build/bin/buttermilk

blood:
	cd lean && lake build buttermilk buttermilk-reference
	node targets/blood/check.mjs lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

pre-commit-test:
	bash scripts/test-pre-commit.sh

# Runs every check above, those that share nothing at the same time.
# `make check CHECK_JOBS=1` runs them one at a time.
check:
	bash scripts/check.sh

# Installs the hook that selects quick checks from staged paths.
setup-hooks:
	git config core.hooksPath .githooks
