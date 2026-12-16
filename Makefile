.PHONY: help lean notebook notebook-dev tree-sitter tree-sitter-strict conformance typescript go java editors check setup-hooks

# Each JavaScript project is an npm workspace (package.json lists them) with its own
# scripts; these targets run them, and `check` runs every project's checks.

help:
	@echo "lean notebook notebook-dev tree-sitter tree-sitter-strict conformance typescript go java editors check setup-hooks"

# Builds the specification and runs its tests; fails if a proof does not hold.
lean:
	cd lean && lake build && lake test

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

# Checks that the IR of every example in targets/conformance/examples matches
# targets/ir.schema.json.
conformance:
	cd lean && lake build buttermilk
	npm run conformance:check

# Writes every example in targets/conformance/examples as TypeScript, in normal and
# test mode; `tsc --strict` checks both, test mode must print and exit as the Lean
# evaluator running `main` does (`buttermilk-reference`), and normal mode as
# expected/ holds.
typescript:
	cd lean && lake build buttermilk buttermilk-reference
	npm run typescript:check

# Writes every example in targets/conformance/examples as Go, in normal and test
# mode; `go vet` checks both, test mode must print and exit as the Lean evaluator
# running `main` does (`buttermilk-reference`), and normal mode as expected/ holds.
go:
	cd lean && lake build buttermilk buttermilk-reference
	targets/go/check.sh lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

# Writes every example in targets/conformance/examples as Java, in normal and test
# mode; `javac -Xlint:all -Werror` checks both, test mode must print and exit as the
# Lean evaluator running `main` does (`buttermilk-reference`), and normal mode as
# expected/ holds. Needs Java 21.
java:
	cd lean && lake build buttermilk buttermilk-reference
	targets/java/check.sh lean/.lake/build/bin/buttermilk lean/.lake/build/bin/buttermilk-reference

# Tests the Cursor and VS Code extension: its coloring, and its errors and
# formatting against the real `buttermilk` command. Tests `buttermilk lsp` as an
# editor sees it. Checks the Zed extension's queries, and reports drift in the
# grammar it pins.
editors:
	cd lean && lake build buttermilk
	npm run vscode:test
	node --test editors/lsp.test.mjs
	node editors/zed/check.mjs

check: notebook lean tree-sitter conformance typescript go java editors

# Runs `make check` before every commit.
setup-hooks:
	git config core.hooksPath .githooks
