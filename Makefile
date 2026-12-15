.PHONY: help lean notebook notebook-dev check setup-hooks

help:
	@echo "lean notebook notebook-dev check setup-hooks"

# Builds the specification and runs its tests; fails if a proof does not hold.
lean:
	cd lean && lake build && lake test

notebook:
	npm run notebook:build

notebook-dev:
	npm run notebook:dev

check: notebook lean

# Runs `make check` before every commit.
setup-hooks:
	git config core.hooksPath .githooks
