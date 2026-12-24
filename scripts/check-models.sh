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
check_exit 1 2 'commute=advance:reset'
check_exit 3 1 'goal=$:done'
check_exit 2 2 'step=advance'
check_exit 2 2 'typo'

# A batch must preserve independent rule scopes and standalone outputs.
cli=lean/.lake/build/bin/buttermilk
cp models/navigation.model "$work/"
printf '\ntest first {\n  advance(start)\n}\n' >> "$work/navigation.bm"
"$cli" test --update "$work/navigation.bm"
printf '%s\n' '[["let","@s","start"],["prove","first","advance",["@s"],"middle"]]' > "$work/a.json"
printf '%s\n' '[["let","@s","middle"],["prove","second","advance",["@s"],"done"]]' > "$work/b.json"
batch() {
  "$bin" --batch "$work/navigation.bm" "$work/navigation.model" "$work/out" "$work/a.json" "$work/b.json"
}
batch > "$work/log"
grep -q 'verified: first' "$work/log"
grep -q 'verified: second' "$work/log"
"$cli" ir "$work/navigation.bm" > "$work/expected"
cmp "$work/expected" "$work/out/program.json"
lean/.lake/build/bin/buttermilk-reference "$work/navigation.bm" > "$work/expected"
cmp "$work/expected" "$work/out/reference.txt"
printf '%s\n' '[["prove","leaked","advance",["@s"],"middle"]]' > "$work/b.json"
if batch > "$work/log" 2>&1; then exit 1; fi
grep -q 'unknown binding @s' "$work/log"
cp "$work/a.json" "$work/b.json"
cp "$work/navigation.bm" "$work/other.bm"
sed 's/navigation.bm/other.bm/' models/navigation.model > "$work/navigation.model"
if batch > "$work/log" 2>&1; then exit 1; fi
grep -q 'must refer to' "$work/log"
cp models/navigation.model "$work/"
printf 'changed\n' > "$work/snapshots/navigation/first.snapshot"
if batch > "$work/log" 2>&1; then exit 1; fi
grep -q 'first' "$work/log"
