#!/usr/bin/env bash
# Runs every check, `make check`: Lean first, which builds what the others use, then
# the others at the same time. Each check's output goes to a log, shown only when it
# fails; the rest still run, so one run reports every failure.
#
# CHECK_JOBS sets how many run at once. Each check uses several processors itself, so
# the default is one for every four processors: one at a time on a small machine.
set -euo pipefail
cd "$(dirname "$0")/.."

logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
export logs MAKE=${MAKE:-make}

processors=$(getconf _NPROCESSORS_ONLN)
jobs=${CHECK_JOBS:-$((processors / 4))}
if ((jobs < 1)); then jobs=1; fi

# Runs the checks it is given in order, all of them even when one fails.
run_checks() {
  local check start failed=0
  for check in "$@"; do
    start=$SECONDS
    if "$MAKE" "$check" > "$logs/$check" 2>&1; then
      echo "✓ $check ($((SECONDS - start))s)"
    else
      failed=1
      # Written at once, so that no other check's line lands inside it.
      printf '%s\n' "✗ $check ($((SECONDS - start))s):
$(cat "$logs/$check")" >&2
    fi
  done
  return $failed
}
export -f run_checks

run_checks pre-commit-test model-check

# The longest first. Checks on one line share files, so they run in order: the
# notebook, the grammar and the editors each generate the grammar.
xargs -P "$jobs" -L 1 bash -c 'run_checks "$@"' _ <<'CHECKS' || { echo "make check failed" >&2; exit 1; }
rust
java
swift
go
notebook tree-sitter editors
typescript
dart
blood
conformance
format
CHECKS
echo "every check passed in ${SECONDS}s, $jobs at a time"
