#!/usr/bin/env bash
# The Go target (notebook: targets/go): for every example in
# targets/conformance/examples, buttermilk-go writes the program twice, in normal
# mode and in test mode, and:
#
# 1. the two are the same before the console (`// The console main is given.`);
# 2. `go vet` accepts both;
# 3. test mode prints exactly what buttermilk-reference prints, the Lean evaluator
#    running `main`, and exits with the same code;
# 4. normal mode prints what expected/<example>.out holds, Go's own format, and
#    exits with the reference's code.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
set -euo pipefail

buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "$0")" && pwd)
examples="$here/../conformance/examples"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
marker="// The console main is given."

# A program up to and including the marker line.
before() { awk -v marker="$marker" '{ print } $0 == marker { exit }' "$1"; }

cd "$here"
go vet ./...
go test ./...
go build -o "$out/buttermilk-go" .

failed=0
for path in "$examples"/*.bm; do
  name=$(basename "$path" .bm)
  dir="$out/$name"
  mkdir -p "$dir/native" "$dir/test"
  "$buttermilk" ir "$path" > "$dir/ir.json"
  "$out/buttermilk-go" "$dir/ir.json" > "$dir/native/main.go"
  "$out/buttermilk-go" --test "$dir/ir.json" > "$dir/test/main.go"

  before "$dir/native/main.go" > "$dir/native.before"
  before "$dir/test/main.go" > "$dir/test.before"
  if ! grep -qxF "$marker" "$dir/native.before" || ! cmp -s "$dir/native.before" "$dir/test.before"; then
    echo "✗ $name: normal and test mode differ before the console" >&2
    diff "$dir/native.before" "$dir/test.before" >&2 || true
    failed=1
    continue
  fi
  for mode in native test; do
    (cd "$dir/$mode" && go vet main.go && go build -o program main.go)
  done

  expected_code=0; "$reference" "$path" > "$dir/expected.txt" || expected_code=$?
  test_code=0; "$dir/test/program" > "$dir/test.txt" || test_code=$?
  native_code=0; "$dir/native/program" > "$dir/native.txt" || native_code=$?

  if ! cmp -s "$dir/expected.txt" "$dir/test.txt" || [ "$test_code" != "$expected_code" ]; then
    echo "✗ $name: test mode differs from buttermilk-reference" >&2
    echo "--- buttermilk-reference (exit $expected_code)" >&2; cat "$dir/expected.txt" >&2
    echo "--- test mode (exit $test_code)" >&2; cat "$dir/test.txt" >&2
    failed=1
  elif ! cmp -s "$here/expected/$name.out" "$dir/native.txt" || [ "$native_code" != "$expected_code" ]; then
    echo "✗ $name: normal mode differs from expected/$name.out" >&2
    echo "--- expected/$name.out (exit $expected_code)" >&2; cat "$here/expected/$name.out" >&2 || true
    echo "--- normal mode (exit $native_code)" >&2; cat "$dir/native.txt" >&2
    failed=1
  else
    echo "✓ $name (exit $expected_code)"
  fi
done

if [ "$failed" != 0 ]; then exit 1; fi
echo "go vet accepts every program; test mode agrees with buttermilk-reference, and normal mode with expected/"
