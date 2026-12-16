.PHONY: help lean notebook notebook-dev tree-sitter check setup-hooks

help:
	@echo "lean notebook notebook-dev tree-sitter check setup-hooks"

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

check: notebook lean tree-sitter

# Runs `make check` before every commit.
setup-hooks:
	git config core.hooksPath .githooks
