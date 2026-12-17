#!/usr/bin/env bash
# The Go target (notebook: targets/go): for every example in
# targets/conformance/examples, buttermilk-go writes generated/, tests/ and agent/,
# and:
#
# 1. `go vet` accepts all three, agent/'s placeholders included;
# 2. tests/, run, with `exit N` added at the end, is exactly what
#    buttermilk-reference records: `main`'s calls to contracts, Console.print(3),
#    then each test's record.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
set -euo pipefail

buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "$0")" && pwd)
examples="$here/../conformance/examples"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

cd "$here"
go vet ./...
go test ./...
go build -o "$out/buttermilk-go" .

failed=0
for path in "$examples"/*.bm; do
  name=$(basename "$path" .bm)
  dir="$out/$name"
  mkdir -p "$dir"
  "$buttermilk" ir "$path" > "$out/$name.json"
  "$out/buttermilk-go" "$out/$name.json" "$dir"
  (cd "$dir" && go vet ./... && go build -o program ./tests)

  "$reference" "$path" > "$dir/expected.txt" || true
  code=0; "$dir/program" > "$dir/actual.txt" || code=$?
  echo "exit $code" >> "$dir/actual.txt"

  if cmp -s "$dir/expected.txt" "$dir/actual.txt"; then
    echo "✓ $name"
  else
    echo "✗ $name: Go differs from buttermilk-reference" >&2
    diff "$dir/expected.txt" "$dir/actual.txt" >&2 || true
    failed=1
  fi
done

if [ "$failed" != 0 ]; then exit 1; fi
echo "go vet accepts every program, and each records the calls buttermilk-reference records"
