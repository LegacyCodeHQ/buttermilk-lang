#!/usr/bin/env bash
set -euo pipefail
bin=lean/.lake/build/bin/buttermilk-model
for config in models/*.model; do
  "$bin" --config "$config"
done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp models/navigation.bm "$work/"
check_exit() {
  local expected=$1 depth=$2 rule=$3 actual=0
  printf '%s\n' navigation.bm initial "$depth" "$rule" > "$work/test.model"
  "$bin" --config "$work/test.model" > "$work/output" 2>&1 || actual=$?
  if [[ "$actual" != "$expected" ]]; then
    cat "$work/output"
    echo "expected exit $expected, got $actual" >&2
    exit 1
  fi
}
check_exit 1 2 'sticky=$:done'
check_exit 3 1 'goal=$:done'
check_exit 2 2 'step=advance'
check_exit 2 2 'typo'
