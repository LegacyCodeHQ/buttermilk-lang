#!/usr/bin/env bash
# The Java target (notebook: targets/java): for every example in
# both conformance example directories, buttermilk-java writes generated/, tests/ and
# agent/, and:
#
# 1. `javac -Xlint:all -Werror` compiles generated/ with tests/, and generated/ with
#    agent/'s placeholders;
# 2. tests.TestRunner, run, prints exactly what buttermilk-reference records,
#    each test's record, and exits as it does;
# 3. for an example whose platform promises something, agent.PromiseTests passes
#    with promises/<example>/kept/'s implementation, and reports exactly
#    promises/<example>/broken.txt with broken/'s.
#
# Needs Java 21 or later: JAVA_HOME's, or else the one macOS or Homebrew has.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
#        check.sh --unit
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
conformance="$here/../conformance"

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

if [ "${1:-}" = "--unit" ]; then
  cd "$here"
  exec ./gradlew --quiet test
fi

buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

cd "$here"
./gradlew --quiet test installDist
tool="$here/build/install/buttermilk-java/bin/buttermilk-java"
mkdir -p "$out/match-check"
"$javac" -Xlint:all -Werror -d "$out/match-check" "$here/check-match/MatchCheck.java"

# Each example on its own, four at a time.
export here conformance out buttermilk reference java javac tool
run_example() {
  path=$1
  example=${path#"$conformance/"}
  failed=0
  dir="$out/${example%.bm}"
  mkdir -p "$dir/classes" "$dir/agent-classes"
  "$buttermilk" ir "$path" > "$dir/program.json"
  "$tool" "$dir/program.json" "$dir"
  args=("$dir/program.json" "$dir/references")
  case "$example" in
    Reporter/finish_import.bm) args+=(module:finish_import) ;;
    Reporter/import_lease.bm) args+=(module:import_lease) ;;
    Reporter/import_checkpoint.bm) args+=(module:import_checkpoint) ;;
    Reporter/import_lifecycle.bm) args+=(module:import_lifecycle) ;;
    Reporter/backfill_pages.bm) args+=(afterWrite afterPublish fold:runBackfillPages) ;;
    Reporter/deduplicate_commits.bm) args+=(module:deduplicate_commits) ;;
    Reporter/activity_days.bm) args+=(module:activity_days) ;;
    Reporter/calendar_activity.bm) args+=(module:calendar_activity) ;;
    Reporter/filter_commit_history.bm) args+=(module:filter_commit_history) ;;
    Reporter/read_activity.bm) args+=(module:read_activity) ;;
    Reporter/repository_activity.bm) args+=(module:repository_activity) ;;
    Reporter/utc_day.bm) args+=(module:utc_day) ;;
    Reporter/page_retry.bm) args+=(module:page_retry) ;;
    Reporter/complete_refresh.bm) args+=(module:complete_refresh) ;;
    Reporter/guarded_retry.bm) args+=(module:guarded_retry) ;;
    Reporter/plan_refresh.bm) args+=(module:plan_refresh) ;;
    Reporter/recovery_policy.bm) args+=(module:recovery_policy) ;;
    Reporter/refresh_schedule.bm) args+=(module:refresh_schedule) ;;
    Reporter/retry_deadline.bm) args+=(module:retry_deadline) ;;
    Reporter/sort_commits.bm) args+=(fold:sortCommits) ;;
    Reporter/installation_access.bm) args+=(module:installation_access) ;;
    Reporter/repository_onboarding.bm) args+=(module:repository_onboarding) ;;
    Reporter/work_eligibility.bm) args+=(module:work_eligibility) ;;
    Reporter/worker_dispatch.bm) args+=(module:worker_dispatch) ;;
    examples/division.bm) args+=(module:division) ;;
    examples/conversions.bm) args+=(module:conversions) ;;
    examples/minutes.bm) args+=(module:minutes) ;;
    examples/folds.bm) args+=(fold:trace fold:addRange fold:traceRange fold:last fold:advanceRange) ;;
  esac
  if ! node "$conformance/match-references.mjs" java "${args[@]}"; then
    failed=1
  elif [ -s "$dir/references/manifest" ] &&
      ! "$java" -cp "$out/match-check" MatchCheck "$dir/generated" "$dir/references"; then
    failed=1
  fi
  if [ "$example" = examples/lease_match.bm ] &&
      ! "$(dirname "$buttermilk")/buttermilk-lease-match-check" java "$dir/generated"; then
    failed=1
  fi
  "$javac" -Xlint:all -Werror -d "$dir/classes" "$dir/generated"/*.java "$dir/tests"/*.java
  "$javac" -Xlint:all -Werror -d "$dir/agent-classes" "$dir/generated"/*.java "$dir/agent"/*.java

  if [[ "$example" = failures/* ]]; then
    if ! node "$conformance/check-expected-failure.mjs" "$reference" "$path" "$java" -cp "$dir/classes" tests.TestRunner; then
      failed=1
    fi
    return $failed
  fi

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

  fixtures="$here/promises/$(basename "${example%.bm}")"
  if [ -f "$dir/agent/PromiseTests.java" ]; then
    for kind in kept broken; do
      cp "$fixtures/$kind"/*.java "$dir/agent/"
      rm -rf "$dir/promise-classes" && mkdir -p "$dir/promise-classes"
      "$javac" -Xlint:all -Werror -d "$dir/promise-classes" "$dir/generated"/*.java "$dir/agent"/*.java
      code=0; "$java" -cp "$dir/promise-classes" agent.PromiseTests > "$dir/$kind.txt" || code=$?
      echo "exit $code" >> "$dir/$kind.txt"
    done
    if ! grep -qx "exit 0" "$dir/kept.txt"; then
      echo "✗ $example: the promises' tests fail an implementation that keeps them" >&2
      cat "$dir/kept.txt" >&2
      failed=1
    elif { cat "$fixtures/broken.txt"; echo "exit 1"; } | cmp -s - "$dir/broken.txt"; then
      echo "✓ $example: its promises hold for an implementation that keeps them, and one that breaks one is reported"
    else
      echo "✗ $example: the promises' tests do not report the broken implementation as expected" >&2
      { cat "$fixtures/broken.txt"; echo "exit 1"; } | diff - "$dir/broken.txt" >&2 || true
      failed=1
    fi
  fi
  return $failed
}
export -f run_example
failed=0
printf '%s\0' "$conformance"/{examples,Reporter,failures}/*.bm | xargs -0 -n 1 -P 4 bash -euo pipefail -c 'run_example "$1"' _ || failed=1

if [ "$failed" != 0 ]; then exit 1; fi
echo "javac accepts every program, and each records the calls buttermilk-reference records"
