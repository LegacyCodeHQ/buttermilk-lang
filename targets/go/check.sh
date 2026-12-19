#!/usr/bin/env bash
# The Go target (notebook: targets/go): for every example in
# both conformance example directories, buttermilk-go writes generated/, tests/ and agent/,
# and:
#
# 1. `go vet` accepts all three, agent/'s placeholders included;
# 2. tests/, run, prints exactly what buttermilk-reference records, each test's
#    record, and exits as it does.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
set -euo pipefail

buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "$0")" && pwd)
conformance="$here/../conformance"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

cd "$here"
go vet ./...
go test ./...
go build -o "$out/buttermilk-go" .

failed=0
for path in "$conformance"/{examples,Reporter}/*.bm; do
  example=${path#"$conformance/"}
  dir="$out/${example%.bm}"
  mkdir -p "$dir"
  "$buttermilk" ir "$path" > "$dir/program.json"
  "$out/buttermilk-go" "$dir/program.json" "$dir"
  (cd "$dir" && go vet ./... && go build -o program ./tests)

  rcode=0; "$reference" "$path" > "$dir/expected.txt" || rcode=$?
  echo "exit $rcode" >> "$dir/expected.txt"
  code=0; "$dir/program" > "$dir/actual.txt" || code=$?
  echo "exit $code" >> "$dir/actual.txt"

  if cmp -s "$dir/expected.txt" "$dir/actual.txt"; then
    echo "✓ $example"
  else
    echo "✗ $example: Go differs from buttermilk-reference" >&2
    diff "$dir/expected.txt" "$dir/actual.txt" >&2 || true
    failed=1
  fi
done

if [ "$failed" != 0 ]; then exit 1; fi
echo "go vet accepts every program, and each records the calls buttermilk-reference records"
