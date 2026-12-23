#!/bin/bash
# Exercise path selection against staged changes in a disposable repository.
set -euo pipefail
hook=$(cd "$(dirname "$0")/.." && pwd)/.githooks/pre-commit
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_PREFIX GIT_COMMON_DIR
mkdir -p "$scratch/bin" "$scratch/repo"
export PATH="$scratch/bin:$PATH"

# Record check selection without requiring every toolchain in this test.
cat > "$scratch/bin/record" <<'MOCK'
#!/bin/bash
printf '%s %s\n' "${0##*/}" "$*"
MOCK
chmod +x "$scratch/bin/record"
for tool in make node go bash cargo swift; do
  ln -s record "$scratch/bin/$tool"
done

cd "$scratch/repo"
git init -q
mkdir -p lean notebook targets/go targets/rust targets/java targets/typescript targets/swift targets/dart targets/blood tree-sitter-buttermilk node_modules/.bin
ln -s "$scratch/bin/record" node_modules/.bin/tree-sitter
printf 'lean source\n' >lean/Existing.lean
printf 'rust source\n' >targets/rust/removed.rs
git add .
git -c core.hooksPath=/dev/null -c user.name=Test -c user.email=test@example.invalid -c commit.gpgsign=false commit -qm fixture

expect() {
  local actual
  actual=$(/bin/bash "$hook")
  if [[ "$actual" != "$1" ]]; then
    printf 'Expected hook output:\n%s\nActual hook output:\n%s\n' "$1" "$actual" >&2
    exit 1
  fi
}

printf 'unstaged Lean edit\n' >>lean/Existing.lean
printf 'new guide\n' >'notebook/quick guide.md'
git add 'notebook/quick guide.md'
expect 'make format'
git reset -q 'notebook/quick guide.md'

mkdir -p dev
printf 'notes\n' >dev/notes.md
git add dev/notes.md
expect ''
git add 'notebook/quick guide.md'

git add lean/Existing.lean
printf 'example\n' >targets/blood/example.bm
printf 'go source\n' >targets/go/main.go
printf 'TS source\n' >targets/typescript/main.ts
printf 'Swift source\n' >targets/swift/main.swift
printf 'Dart source\n' >targets/dart/main.dart
printf 'grammar\n' >tree-sitter-buttermilk/grammar.js
git add targets/blood/example.bm targets/go/main.go targets/typescript/main.ts targets/swift/main.swift targets/dart/main.dart tree-sitter-buttermilk/grammar.js
git mv targets/rust/removed.rs targets/java/moved.java
expect 'make model-check
make format conformance
tree-sitter test --config-path config.json
node --test targets/typescript/buttermilk-ts.test.ts
go test ./...
bash targets/java/check.sh --unit
cargo test --locked
swift test
bash targets/dart/check.sh --unit
make blood'

printf 'bad spacing \n' >'notebook/quick guide.md'
git add 'notebook/quick guide.md'
if /bin/bash "$hook" >"$scratch/whitespace.log" 2>&1; then
  printf 'Expected the staged whitespace error to stop the hook\n' >&2
  exit 1
fi
grep -q 'trailing whitespace' "$scratch/whitespace.log"
printf 'Pre-commit path selection and whitespace checks passed\n'
