.PHONY: help lean notebook notebook-dev tree-sitter typescript editors check setup-hooks

help:
	@echo "lean notebook notebook-dev tree-sitter typescript editors check setup-hooks"

# Builds the specification and runs its tests; fails if a proof does not hold.
lean:
	cd lean && lake build && lake test

notebook:
	npm run notebook:build

notebook-dev:
	npm run notebook:dev

# Generates the tree-sitter grammar, runs its corpus, and fails on any text it and
# `buttermilk ast` do not both read or both refuse.
tree-sitter:
	cd lean && lake build buttermilk
	npm run tree-sitter:check

# Transpiles every example in typescript/examples, type-checks it with `tsc --strict`,
# runs it with Node, and fails if it prints anything but what `buttermilk eval` gives.
typescript:
	cd lean && lake build buttermilk
	node typescript/check.mjs lean/.lake/build/bin/buttermilk

# Tests the Cursor and VS Code extension's coloring.
editors:
	npm run vscode:test

check: notebook lean tree-sitter typescript editors

# Runs `make check` before every commit.
setup-hooks:
	git config core.hooksPath .githooks
