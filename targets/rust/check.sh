#!/usr/bin/env bash
# The Rust target (notebook: targets/rust): for every example in both
# conformance example directories, buttermilk-rust writes a Cargo workspace,
# generated/, tests/ and agent/, and:
#
# 1. `cargo build`, with every warning an error, accepts all three, agent/'s
#    placeholders included, and so does `cargo clippy` where it is installed. One
#    workspace holds every example's crates, so that Cargo builds them at the same
#    time;
# 2. tests/, run, prints exactly what buttermilk-reference records, each test's
#    record, and exits as it does;
# 3. for an example whose platform promises something, agent/tests/promises.rs, in
#    the workspace written for it, passes with testdata/promises/<example>/kept/'s implementation, and reports
#    exactly testdata/promises/<example>/broken.txt with broken/'s;
# 4. once, an application depends on the generated/ and agent/ crates of two
#    programs that declare the same names, points.bm and meters.bm, and builds
#    and runs in one workspace: the crates are named after their programs.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
set -euo pipefail

buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "$0")" && pwd)
conformance="$here/../conformance"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# A warning is an error, in buttermilk-rust and in what it writes.
export RUSTFLAGS="-Dwarnings"
clippy=0
if cargo clippy --version > /dev/null 2>&1; then
  clippy=1
else
  echo "cargo clippy is not installed: checking with cargo build only" >&2
fi

cd "$here"
if [ "$clippy" = 1 ]; then cargo clippy -q --all-targets; fi
cargo test -q
cargo build -q
generator="$here/target/debug/buttermilk-rust"

# One target directory for every example, so each builds only its own crates.
export CARGO_TARGET_DIR="$out/target"

# The executable of agent/'s promises' tests, built, for the program named $1.
promises_test() {
  cargo test -q -p "$1-agent" --test promises --no-run --message-format=json \
    | sed -n 's/.*"executable":"\([^"]*\)".*/\1/p' | tail -n 1
}

examples() { printf '%s\0' "$conformance"/{examples,Reporter,failures}/*.bm; }

# 1. Every example, written into a workspace of its own, and its crates copied into
# the one that holds them all.
all="$out/all"
export buttermilk reference generator conformance out all
write_example() {
  example=${1#"$conformance/"}
  dir="$out/${example%.bm}"
  crates="$all/$(basename "$dir")"
  mkdir -p "$dir" "$crates"
  "$buttermilk" ir "$1" > "$dir/program.json"
  "$generator" "$dir/program.json" "$dir"
  cp -R "$dir/generated" "$dir/tests" "$dir/agent" "$crates/"
}
export -f write_example
examples | xargs -0 -n 1 -P 4 bash -euo pipefail -c 'write_example "$1"' _

{
  echo '[workspace]'
  echo 'resolver = "3"'
  echo 'members = ['
  for crates in "$all"/*/; do
    for crate in generated tests agent; do echo "  \"$(basename "$crates")/$crate\","; done
  done
  echo ']'
} > "$all/Cargo.toml"
(cd "$all" && cargo build -q --workspace --all-targets)
if [ "$clippy" = 1 ]; then (cd "$all" && cargo clippy -q --workspace --all-targets); fi

# 2. What each example records.
run_example() {
  path=$1
  example=${path#"$conformance/"}
  dir="$out/${example%.bm}"
  # The program's name, as its packages start: long_values.bm's is long-values.
  runner="$CARGO_TARGET_DIR/debug/$(basename "$dir" | tr _ -)-tests"
  args=("$dir/program.json" "$dir/generated")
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
  node "$conformance/rust-match-check.mjs" "${args[@]}" || return 1

  if [[ "$example" = failures/* ]]; then
    node "$conformance/check-expected-failure.mjs" "$reference" "$path" "$runner"
    return
  fi

  code=0; "$reference" "$path" > "$dir/expected.txt" || code=$?
  echo "exit $code" >> "$dir/expected.txt"
  code=0; "$runner" > "$dir/actual.txt" || code=$?
  echo "exit $code" >> "$dir/actual.txt"
  if cmp -s "$dir/expected.txt" "$dir/actual.txt"; then
    echo "✓ $example"
  else
    echo "✗ $example: Rust differs from buttermilk-reference" >&2
    diff "$dir/expected.txt" "$dir/actual.txt" >&2 || true
    return 1
  fi
}
export -f run_example
failed=0
examples | xargs -0 -n 1 -P 4 bash -euo pipefail -c 'run_example "$1"' _ || failed=1

# 3. The promises' tests, for each example whose platform promises something.
for tests in $(grep -l '^fn check<' "$out"/{examples,Reporter}/*/agent/tests/promises.rs); do
  dir=${tests%/agent/tests/promises.rs}
  example=${dir#"$out/"}.bm
  program=$(basename "$dir" | tr _ -)
  fixtures="$here/testdata/promises/$(basename "$dir")"
  cp "$fixtures"/kept/*.rs "$dir/agent/src/"
  if ! "$(cd "$dir" && promises_test "$program")" > "$dir/kept.txt"; then
    echo "✗ $example: the promises' tests fail an implementation that keeps them" >&2
    cat "$dir/kept.txt" >&2
    failed=1
  fi
  cp "$fixtures"/broken/*.rs "$dir/agent/src/"
  code=0; "$(cd "$dir" && promises_test "$program")" > "$dir/broken.txt" || code=$?
  if [ "$code" = 1 ] && cmp -s "$fixtures/broken.txt" "$dir/broken.txt"; then
    echo "✓ $example: its promises hold for an implementation that keeps them, and one that breaks one is reported"
  else
    echo "✗ $example: the promises' tests do not report the broken implementation as expected (exit $code)" >&2
    diff "$fixtures/broken.txt" "$dir/broken.txt" >&2 || true
    failed=1
  fi
done

# 4. Two programs in one application. points.bm and meters.bm each declare Meters
# and main; each was written above into a workspace of its own, as an agent
# would. The application depends on both programs' crates by path.
app="$out/app"
mkdir -p "$app/src"
cat > "$app/Cargo.toml" <<'TOML'
[package]
name = "app"
version = "0.1.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
points-generated = { path = "../examples/points/generated" }
points-agent = { path = "../examples/points/agent" }
meters-generated = { path = "../examples/meters/generated" }
meters-agent = { path = "../examples/meters/agent" }
TOML
cat > "$app/src/main.rs" <<'RUST'
use points::Show;

fn main() {
    let _console: (points_agent::ConsoleImpl, meters_agent::ConsoleImpl) =
        (points_agent::new_console_impl(), meters_agent::new_console_impl());
    let step: points::Meters = points::Meters(2) + points::Meters(3);
    let total: meters::Meters = meters::TOTAL.clone() + meters::Meters(1);
    println!("{} {} {}", points::MOVED.show(), step.show(), meters::Show::show(&total));
}
RUST
(cd "$app" && cargo build -q)
if [ "$clippy" = 1 ]; then (cd "$app" && cargo clippy -q); fi
expected="(x = 3, y = 5) 5 7"
actual=$("$CARGO_TARGET_DIR/debug/app")
if [ "$actual" = "$expected" ]; then
  echo "✓ two programs, points.bm and meters.bm, build and run in one application"
else
  echo "✗ two programs in one application print $actual, not $expected" >&2
  failed=1
fi

if [ "$failed" != 0 ]; then exit 1; fi
echo "cargo build accepts every program, and each records the calls buttermilk-reference records"
