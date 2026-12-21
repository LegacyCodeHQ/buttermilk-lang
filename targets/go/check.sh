#!/usr/bin/env bash
# The Go target (notebook: targets/go): for every example in
# both conformance example directories, buttermilk-go writes generated/, tests/ and agent/,
# and:
#
# 1. `go vet` accepts all three, agent/'s placeholders included;
# 2. tests/, run, prints exactly what buttermilk-reference records, each test's
#    record, and exits as it does;
# 3. for an example whose platform promises something, agent/promises_test.go
#    passes with testdata/promises/<example>/kept/'s implementation, and reports
#    exactly testdata/promises/<example>/broken.txt with broken/'s.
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
go build -o "$out/check-match" ./cmd/check-match

failed=0
for path in "$conformance"/{examples,Reporter}/*.bm "$conformance"/failures/*.bm; do
  example=${path#"$conformance/"}
  dir="$out/${example%.bm}"
  mkdir -p "$dir"
  "$buttermilk" ir "$path" > "$dir/program.json"
  "$out/buttermilk-go" "$dir/program.json" "$dir"
  args=("$dir/program.json" "$dir/references.json")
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
  if ! node "$conformance/match-references.mjs" go "${args[@]}" ||
      ! "$out/check-match" "$dir/generated" "$dir/references.json"; then
    failed=1
  fi
  if [ "$example" = examples/lease_match.bm ] &&
      ! "$(dirname "$buttermilk")/buttermilk-lease-match-check" go "$dir/generated"; then
    failed=1
  fi
  (cd "$dir" && go vet ./... && go build -o program ./tests)

  if [[ "$example" = failures/* ]]; then
    if ! node "$conformance/check-expected-failure.mjs" "$reference" "$path" "$dir/program"; then
      failed=1
    fi
    continue
  fi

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

  fixtures="$here/testdata/promises/$(basename "${example%.bm}")"
  if [ -f "$dir/agent/promises_test.go" ]; then
    cp "$fixtures"/kept/*.go "$dir/agent/"
    (cd "$dir" && go test -c -o promises.test ./agent)
    if ! "$dir/promises.test" > "$dir/kept.txt"; then
      echo "✗ $example: the promises' tests fail an implementation that keeps them" >&2
      cat "$dir/kept.txt" >&2
      failed=1
    fi
    cp "$fixtures"/broken/*.go "$dir/agent/"
    (cd "$dir" && go test -c -o promises.test ./agent)
    code=0; "$dir/promises.test" > "$dir/broken.raw" || code=$?
    grep -vE '^(--- FAIL|FAIL$|PASS$)' "$dir/broken.raw" > "$dir/broken.txt" || true
    if [ "$code" = 1 ] && cmp -s "$fixtures/broken.txt" "$dir/broken.txt"; then
      echo "✓ $example: its promises hold for an implementation that keeps them, and one that breaks one is reported"
    else
      echo "✗ $example: the promises' tests do not report the broken implementation as expected (exit $code)" >&2
      diff "$fixtures/broken.txt" "$dir/broken.txt" >&2 || true
      failed=1
    fi
  fi
done

if [ "$failed" != 0 ]; then exit 1; fi
echo "go vet accepts every program, and each records the calls buttermilk-reference records"
