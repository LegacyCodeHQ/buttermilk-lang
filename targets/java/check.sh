#!/usr/bin/env bash
# The Java target (notebook: targets/java): for every example in
# targets/conformance/examples, buttermilk-java writes the program twice, in normal
# mode and in test mode, and:
#
# 1. the two are the same before the console (`// The console main is given.`);
# 2. `javac -Xlint:all -Werror` accepts both;
# 3. test mode prints exactly what buttermilk-reference prints, the Lean evaluator
#    running `main`, and exits with the same code;
# 4. normal mode prints what expected/<example>.out holds, Java's own format, and
#    exits with the reference's code.
#
# Needs Java 21 or later: JAVA_HOME's, or else the one macOS or Homebrew has.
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

# The major version of the Java at $1, or 0.
major() { "$1/bin/java" -XshowSettings:properties -version 2>&1 | awk -F' = ' '/java.specification.version/ { print $2 }' || echo 0; }

if [ -z "${JAVA_HOME:-}" ] || [ "$(major "$JAVA_HOME")" -lt 21 ]; then
  for home in "$(/usr/libexec/java_home -v 21+ 2>/dev/null || true)" /opt/homebrew/opt/openjdk@21/libexec/openjdk.jdk/Contents/Home; do
    if [ -n "$home" ] && [ -x "$home/bin/java" ] && [ "$(major "$home")" -ge 21 ]; then
      export JAVA_HOME="$home"
      break
    fi
  done
fi
if [ -z "${JAVA_HOME:-}" ] || [ "$(major "$JAVA_HOME")" -lt 21 ]; then
  echo "✗ Java 21 or later is needed: install it (brew install openjdk@21) or set JAVA_HOME" >&2
  exit 1
fi
java="$JAVA_HOME/bin/java"
javac="$JAVA_HOME/bin/javac"

# A program up to and including the marker line.
before() { awk -v marker="$marker" '{ print } $0 == marker { exit }' "$1"; }

cd "$here"
./gradlew --quiet test installDist
tool="$here/build/install/buttermilk-java/bin/buttermilk-java"

failed=0
for path in "$examples"/*.bm; do
  name=$(basename "$path" .bm)
  dir="$out/$name"
  mkdir -p "$dir/native" "$dir/test"
  "$buttermilk" ir "$path" > "$dir/ir.json"
  "$tool" "$dir/ir.json" > "$dir/native/Main.java"
  "$tool" --test "$dir/ir.json" > "$dir/test/Main.java"

  before "$dir/native/Main.java" > "$dir/native.before"
  before "$dir/test/Main.java" > "$dir/test.before"
  if ! grep -qxF "$marker" "$dir/native.before" || ! cmp -s "$dir/native.before" "$dir/test.before"; then
    echo "✗ $name: normal and test mode differ before the console" >&2
    diff "$dir/native.before" "$dir/test.before" >&2 || true
    failed=1
    continue
  fi
  for mode in native test; do
    "$javac" -Xlint:all -Werror -d "$dir/$mode/classes" "$dir/$mode/Main.java"
  done

  expected_code=0; "$reference" "$path" > "$dir/expected.txt" || expected_code=$?
  test_code=0; "$java" -cp "$dir/test/classes" Main > "$dir/test.txt" || test_code=$?
  native_code=0; "$java" -cp "$dir/native/classes" Main > "$dir/native.txt" || native_code=$?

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
echo "javac accepts every program; test mode agrees with buttermilk-reference, and normal mode with expected/"
