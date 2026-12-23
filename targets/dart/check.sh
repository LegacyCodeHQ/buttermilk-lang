#!/usr/bin/env bash
# The Dart target (notebook: targets/dart): for every example in the conformance
# directories, buttermilk-dart writes three packages, generated/, tests/ and
# agent/, and:
#
# 1. `dart analyze`, with strict casts, inference and raw types, reports nothing for
#    any of them, agent/'s placeholders included. One workspace holds every example's
#    packages, so that Dart analyzes them all at once;
# 2. tests/, run, prints exactly what buttermilk-reference records, each test's
#    record, and exits as it does;
# 3. promises.bm, in the workspace written for it, passes its promises' tests with
#    testdata/promises/promises/kept/'s implementation, and reports exactly
#    broken.txt with broken/'s;
# 4. an application depends on the packages of two programs that declare the same
#    names, points.bm and meters.bm, and runs. It also checks what no example can: an
#    `int` wraps, and a value outside its range stops, and can be caught.
#
# Nothing is downloaded: no package here has a dependency from outside.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
#        check.sh --unit   only buttermilk-dart's own tests, and its analysis
set -euo pipefail

unit=0
if [ "${1:-}" = --unit ]; then unit=1; else
  buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
  reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
fi
here=$(cd "$(dirname "$0")" && pwd)
conformance="$here/../conformance"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# Dart itself. Flutter's `dart` is a script that takes a lock each time it starts.
echo 'import "dart:io"; void main() => print(Platform.resolvedExecutable);' > "$out/dart.dart"
dart=$(dart "$out/dart.dart")

get() { (cd "$1" && "$dart" pub get --offline > "$out/get.txt" 2>&1) || { cat "$out/get.txt" >&2; return 1; }; }

# Analyzes a folder, any report an error, and shows what it says only when it fails.
analyze() {
  local log
  log=$(mktemp "$out/analyze.XXXXXX")
  "$dart" analyze --fatal-infos "$1" > "$log" 2>&1 && return
  # The Dart that Flutter holds may lack the compiled analyzer, and says so.
  if grep -q 'analysis_server_aot' "$log" && "$dart" analyze --no-use-aot-snapshot --fatal-infos "$1" > "$log" 2>&1; then return; fi
  cat "$log" >&2
  return 1
}

get "$here"
if [ "$unit" = 1 ]; then
  analyze "$here"
  "$dart" "$here/test/target_test.dart"
  exit
fi
"$dart" compile exe "$here/bin/buttermilk_dart.dart" -o "$out/buttermilk-dart" > "$out/compile.txt" 2>&1 || { cat "$out/compile.txt" >&2; exit 1; }

# 1. Every example, written into a folder of its own and listed in one workspace.
export buttermilk out dart
write_example() {
  dir="$out/all/$(basename "$1" .bm)"
  mkdir -p "$dir"
  "$buttermilk" ir "$1" > "$dir/program.json"
  "$out/buttermilk-dart" "$dir/program.json" "$dir"
}
export -f write_example
printf '%s\0' "$conformance"/{examples,Reporter,failures}/*.bm | xargs -0 -n 1 -P 4 bash -euo pipefail -c 'write_example "$1"' _

# 3 and 4 use workspaces of their own.
mkdir -p "$out/kept" "$out/broken" "$out/app/bin"
for example in points meters minutes; do cp -R "$out/all/$example" "$out/app/$example"; done
for kind in kept broken; do
  cp -R "$out/all/promises" "$out/$kind/promises"
  cp "$here/testdata/promises/promises/$kind"/*.dart "$out/$kind/promises/agent/lib/"
done

{
  printf 'name: all\npublish_to: none\nenvironment:\n  sdk: ^3.7.0\nworkspace:\n'
  for dir in "$out"/all/*/; do
    # The example's own workspace gives way to this one.
    rm "$dir/pubspec.yaml"
    for folder in generated tests agent; do echo "  - $(basename "$dir")/$folder"; done
  done
} > "$out/all/pubspec.yaml"

cat > "$out/app/pubspec.yaml" <<'YAML'
name: app
publish_to: none
environment:
  sdk: ^3.7.0
dependencies:
  points: {path: points/generated}
  points_agent: {path: points/agent}
  meters: {path: meters/generated}
  meters_agent: {path: meters/agent}
  minutes: {path: minutes/generated}
YAML
cat > "$out/app/bin/app.dart" <<'DART'
import 'package:meters/meters.dart' as meters;
import 'package:meters_agent/console_impl.dart' as meters_agent;
import 'package:minutes/minutes.dart' as minutes;
import 'package:points/points.dart' as points;
import 'package:points_agent/console_impl.dart' as points_agent;

final class Store implements minutes.Store {
  final int minute;
  Store(this.minute);

  @override
  minutes.Minute previous() => minutes.Minute(minute);
}

void half({required int answer, required int minute}) {
  final now = minutes.Now(
    minute: minutes.Minute(minute),
    earlier: minutes.Minutes([const minutes.Minute(0)]),
    offset: const minutes.Offset(0),
  );
  print(minutes.half(Store(answer), now).show());
}

void main(List<String> arguments) {
  switch (arguments.firstOrNull) {
    case 'parameter':
      half(answer: 0, minute: 60);
    case 'answer':
      half(answer: 75, minute: 59);
    default:
      half(answer: 0, minute: 59);
      final consoles = <Object>[points_agent.ConsoleImpl(), meters_agent.ConsoleImpl()];
      final points.Meters step = const points.Meters(2) + const points.Meters(3);
      final meters.Meters total = meters.total + const meters.Meters(1);
      print('${consoles.length} ${points.moved.show()} ${step.show()} ${total.show()}');
      // The largest `int`, and one more: the reference, whose numbers have no end,
      // cannot check that it wraps.
      print((const points.Meters(2147483647) + const points.Meters(1)).show());
      try {
        half(answer: 0, minute: 60);
      } on minutes.BoundaryError catch (error) {
        print('caught ${error.message}');
      }
  }
}
DART

# These share nothing, so they run at the same time.
for folder in all kept/promises broken/promises app; do get "$out/$folder"; done
pids=()
"$dart" "$here/test/target_test.dart" > "$out/unit.txt" 2>&1 & pids+=($!)
cp "$here/analysis_options.yaml" "$out/all/"
analyze "$here" & pids+=($!)
analyze "$out/all" & pids+=($!)
analyze "$out/app/bin" & pids+=($!)
failed=0
for i in "${!pids[@]}"; do
  if ! wait "${pids[$i]}"; then
    failed=1
    if [ "$i" = 0 ]; then cat "$out/unit.txt" >&2; fi
  fi
done
if [ "$failed" != 0 ]; then exit 1; fi

# 2. What each example records.
export conformance reference
run_example() {
  example=${1#"$conformance/"}
  dir="$out/all/$(basename "$1" .bm)"
  runner=("$dart" "$dir"/tests/bin/*_tests.dart)
  if [[ "$example" = failures/* ]]; then
    node "$conformance/check-expected-failure.mjs" "$reference" "$1" "${runner[@]}"
    return
  fi
  code=0; "$reference" "$1" > "$dir/expected.txt" || code=$?
  echo "exit $code" >> "$dir/expected.txt"
  # A program that never ends is stopped after 30 seconds, and fails.
  code=0; perl -e 'alarm 30; exec @ARGV' "${runner[@]}" > "$dir/actual.txt" || code=$?
  echo "exit $code" >> "$dir/actual.txt"
  if cmp -s "$dir/expected.txt" "$dir/actual.txt"; then
    echo "✓ $example"
  else
    echo "✗ $example: Dart differs from buttermilk-reference" >&2
    diff "$dir/expected.txt" "$dir/actual.txt" >&2 || true
    return 1
  fi
}
export -f run_example
printf '%s\0' "$conformance"/{examples,Reporter,failures}/*.bm | xargs -0 -n 1 -P 4 bash -euo pipefail -c 'run_example "$1"' _ || failed=1

# 3. The promises' tests.
promises_test() { (cd "$out/$1/promises" && "$dart" run promises_agent:promises); }
if ! promises_test kept > "$out/kept.txt"; then
  echo "✗ the promises' tests fail an implementation that keeps them" >&2
  cat "$out/kept.txt" >&2
  failed=1
fi
code=0; promises_test broken > "$out/broken.txt" || code=$?
if [ "$code" = 1 ] && cmp -s "$here/testdata/promises/promises/broken.txt" "$out/broken.txt"; then
  echo "✓ promises.bm: its promises hold for an implementation that keeps them, and one that breaks one is reported"
else
  echo "✗ the promises' tests do not report the broken implementation as expected (exit $code)" >&2
  diff "$here/testdata/promises/promises/broken.txt" "$out/broken.txt" >&2 || true
  failed=1
fi

# 4. The application.
app() { "$dart" "$out/app/bin/app.dart" "$@"; }
expected=$'first\n2 (x = 3, y = 5) 5 7\n-2147483648\ncaught half: now.minute: 60 is outside Minute\'s range 0..<60'
actual=$(app) || failed=1
if [ "$actual" = "$expected" ]; then
  echo "✓ two programs that declare the same names run in one application"
else
  echo "✗ the application prints $actual, not $expected" >&2
  failed=1
fi
outside() {
  if app "$1" > /dev/null 2> "$out/outside.txt"; then
    echo "✗ a value outside its range ($1) does not stop the program" >&2
    failed=1
  elif grep -qF "BoundaryError: $2" "$out/outside.txt"; then
    echo "✓ a value outside its range ($1) stops the program and says where it came in"
  else
    echo "✗ a value outside its range ($1) stops the program with:" >&2
    cat "$out/outside.txt" >&2
    failed=1
  fi
}
outside parameter "half: now.minute: 60 is outside Minute's range 0..<60"
outside answer "Store.previous: 75 is outside Minute's range 0..<60"

if [ "$failed" != 0 ]; then exit 1; fi
echo "dart analyze accepts every program, and each records the calls buttermilk-reference records"
