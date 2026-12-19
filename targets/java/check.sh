#!/usr/bin/env bash
# The Java target (notebook: targets/java): for every example in
# both conformance example directories, buttermilk-java writes generated/, tests/ and
# agent/, and:
#
# 1. `javac -Xlint:all -Werror` compiles generated/ with tests/, and generated/ with
#    agent/'s placeholders;
# 2. tests.TestRunner, run, prints exactly what buttermilk-reference records,
#    each test's record, and exits as it does.
#
# Needs Java 21 or later: JAVA_HOME's, or else the one macOS or Homebrew has.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
set -euo pipefail

buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "$0")" && pwd)
conformance="$here/../conformance"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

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

cd "$here"
./gradlew --quiet test installDist
tool="$here/build/install/buttermilk-java/bin/buttermilk-java"

failed=0
for path in "$conformance"/{examples,Reporter}/*.bm; do
  example=${path#"$conformance/"}
  dir="$out/${example%.bm}"
  mkdir -p "$dir/classes" "$dir/agent-classes"
  "$buttermilk" ir "$path" > "$dir/program.json"
  "$tool" "$dir/program.json" "$dir"
  "$javac" -Xlint:all -Werror -d "$dir/classes" "$dir/generated"/*.java "$dir/tests"/*.java
  "$javac" -Xlint:all -Werror -d "$dir/agent-classes" "$dir/generated"/*.java "$dir/agent"/*.java

  rcode=0; "$reference" "$path" > "$dir/expected.txt" || rcode=$?
  echo "exit $rcode" >> "$dir/expected.txt"
  code=0; "$java" -cp "$dir/classes" tests.TestRunner > "$dir/actual.txt" || code=$?
  echo "exit $code" >> "$dir/actual.txt"

  if cmp -s "$dir/expected.txt" "$dir/actual.txt"; then
    echo "✓ $example"
  else
    echo "✗ $example: Java differs from buttermilk-reference" >&2
    diff "$dir/expected.txt" "$dir/actual.txt" >&2 || true
    failed=1
  fi
done

if [ "$failed" != 0 ]; then exit 1; fi
echo "javac accepts every program, and each records the calls buttermilk-reference records"
