#!/usr/bin/env bash
# The Go target (notebook: targets/go): for every example in
# targets/conformance/examples, buttermilk-go writes buttermilk.go, and:
#
# 1. `go vet` accepts it with the check's own implementation of each contract the
#    example declares, testdata/<contract>_impl.go, which records each call:
#    Console.print(3);
# 2. run, with `exit N` added at the end, it is exactly what buttermilk-reference
#    records.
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

# A contract's implementation file: Console is console_impl.go, FileStore
# file_store_impl.go.
implFile() { echo "$1" | sed -E 's/([a-z0-9])([A-Z])/\1_\2/g' | tr '[:upper:]' '[:lower:]' | sed 's/$/_impl.go/'; }

failed=0
for path in "$examples"/*.bm; do
  name=$(basename "$path" .bm)
  dir="$out/$name"
  mkdir -p "$dir"
  "$buttermilk" ir "$path" > "$dir/ir.json"
  "$out/buttermilk-go" "$dir/ir.json" > "$dir/buttermilk.go"
  for contract in $(node -e 'for (const c of JSON.parse(require("fs").readFileSync(0, "utf8")).contracts) console.log(c.name)' < "$dir/ir.json"); do
    cp "$here/testdata/$(implFile "$contract")" "$dir/"
  done
  (cd "$dir" && go vet ./*.go && go build -o program ./*.go)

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
