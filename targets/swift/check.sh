#!/usr/bin/env bash
# The Swift target (notebook: targets/swift): for every example in the
# conformance directories, buttermilk-swift writes a package, generated/, tests/
# and agent/, and:
#
# 1. `swift build`, with every warning an error, accepts all of them, agent/'s
#    placeholders included. One package holds every example's modules, so that
#    Swift builds them at the same time;
# 2. tests/, run, prints exactly what buttermilk-reference records, each test's
#    record, and exits as it does;
# 3. promises.bm, built from the Package.swift written for it, passes its
#    promises' tests with testdata/promises/promises/kept/'s implementation, and
#    reports exactly broken.txt with broken/'s;
# 4. an application depends on the packages of two programs that declare the same
#    names, points.bm and meters.bm, and builds and runs. It also checks what no
#    example can: a value outside its range stops, and text is compared as written.
#
# Usage: check.sh <path to buttermilk> <path to buttermilk-reference>
set -euo pipefail

buttermilk=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
reference=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "$0")" && pwd)
conformance="$here/../conformance"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# Runs `swift build` with every warning an error, and shows what it says only
# when it fails.
build() {
  local log
  log=$(mktemp "$out/build.XXXXXX")
  if ! swift build -Xswiftc -warnings-as-errors "$@" > "$log" 2>&1; then
    grep -E 'error:|warning:' "$log" >&2 || cat "$log" >&2
    return 1
  fi
}

build --package-path "$here"
generator="$(swift build --package-path "$here" --show-bin-path)/buttermilk-swift"

# 1. Every example, written into a folder of its own and listed in one package.
export buttermilk generator out
write_example() {
  dir="$out/all/$(basename "$1" .bm)"
  mkdir -p "$dir"
  "$buttermilk" ir "$1" > "$dir/program.json"
  "$generator" "$dir/program.json" "$dir"
}
export -f write_example
printf '%s\0' "$conformance"/{examples,Reporter,failures}/*.bm | xargs -0 -n 1 -P 4 bash -euo pipefail -c 'write_example "$1"' _

{
  echo '// swift-tools-version: 6.0'
  echo 'import PackageDescription'
  echo 'let package = Package(name: "all", targets: ['
  for dir in "$out"/all/*/; do
    # Each target as the example's own Package.swift lists it, from its folder.
    grep -E '^        \.(target|executableTarget)\(' "$dir/Package.swift" | sed "s#path: \"#path: \"$(basename "$dir")/#"
  done
  echo '])'
} > "$out/all/Package.swift"

# 3 and 4 use packages of their own, which the next step does not touch.
mkdir -p "$out/kept" "$out/broken" "$out/app/Sources/App"
for example in points meters minutes promises; do cp -R "$out/all/$example" "$out/app/$example"; done
for kind in kept broken; do
  cp -R "$out/all/promises" "$out/$kind/promises"
  cp "$here/testdata/promises/promises/$kind"/*.swift "$out/$kind/promises/agent/src/"
done

cat > "$out/app/Package.swift" <<'SWIFT'
// swift-tools-version: 6.0
import PackageDescription

let package = Package(
    name: "app",
    dependencies: ["points", "meters", "minutes", "promises"].map { .package(path: $0) },
    targets: [
        .executableTarget(name: "App", dependencies: [
            .product(name: "Points", package: "points"),
            .product(name: "PointsAgent", package: "points"),
            .product(name: "Meters_", package: "meters"),
            .product(name: "MetersAgent", package: "meters"),
            .product(name: "Minutes_", package: "minutes"),
            .product(name: "Promises", package: "promises"),
        ]),
    ]
)
SWIFT
cat > "$out/app/Sources/App/main.swift" <<'SWIFT'
import Meters_
import MetersAgent
import Minutes_
import Points
import PointsAgent
import Promises

final class Store: Minutes_.Store {
    let minute: Int32
    init(_ minute: Int32) { self.minute = minute }
    func previous() -> Minutes_.Minute { Minutes_.Minute(minute) }
}

func half(answer: Int32, minute: Int32) {
    let now = Minutes_.Now(minute: Minutes_.Minute(minute), earlier: Minutes_.Minutes([Minutes_.Minute(0)]), offset: Minutes_.Offset(0))
    print(Minutes_.half(store: Store(answer), now: now).show())
}

switch CommandLine.arguments.dropFirst().first {
case "parameter": half(answer: 0, minute: 60)
case "answer": half(answer: 75, minute: 59)
default:
    half(answer: 0, minute: 59)
    _ = (PointsAgent.ConsoleImpl(), MetersAgent.ConsoleImpl())
    let step: Points.Meters = Points.Meters(2) + Points.Meters(3)
    let total: Meters_.Meters = Meters_.total + Meters_.Meters(1)
    print(Points.moved.show(), step.show(), total.show())
    // One letter, written as one scalar and as two: Swift's String holds them equal.
    let one = Promises.Path("\u{e9}"), two = Promises.Path("e\u{301}")
    print(one == two, Set([one, two]).count, two < one)
}
SWIFT

# The builds share nothing, so they run at the same time. Two jobs of Swift's own
# each for the small ones leave the processors to the large one.
pids=()
swift test --package-path "$here" > "$out/unit.txt" 2>&1 & pids+=($!)
build --package-path "$out/all" & pids+=($!)
build --package-path "$out/kept/promises" --product PromisesPromises -j 2 & pids+=($!)
build --package-path "$out/broken/promises" --product PromisesPromises -j 2 & pids+=($!)
build --package-path "$out/app" -j 2 & pids+=($!)
failed=0
for i in "${!pids[@]}"; do
  if ! wait "${pids[$i]}"; then
    failed=1
    if [ "$i" = 0 ]; then cat "$out/unit.txt" >&2; fi
  fi
done
if [ "$failed" != 0 ]; then exit 1; fi

# 2. What each example records.
bin=$(swift build --package-path "$out/all" --show-bin-path)
export bin conformance reference
run_example() {
  example=${1#"$conformance/"}
  dir="$out/all/$(basename "$1" .bm)"
  runner="$bin/$(sed -n 's/.*executableTarget(name: "\([^"]*Tests\)".*/\1/p' "$dir/Package.swift")"
  if [[ "$example" = failures/* ]]; then
    node "$conformance/check-expected-failure.mjs" "$reference" "$1" "$runner"
    return
  fi
  code=0; "$reference" "$1" > "$dir/expected.txt" || code=$?
  echo "exit $code" >> "$dir/expected.txt"
  code=0; "$runner" > "$dir/actual.txt" || code=$?
  echo "exit $code" >> "$dir/actual.txt"
  if cmp -s "$dir/expected.txt" "$dir/actual.txt"; then
    echo "✓ $example"
  else
    echo "✗ $example: Swift differs from buttermilk-reference" >&2
    diff "$dir/expected.txt" "$dir/actual.txt" >&2 || true
    return 1
  fi
}
export -f run_example
printf '%s\0' "$conformance"/{examples,Reporter,failures}/*.bm | xargs -0 -n 1 -P 4 bash -euo pipefail -c 'run_example "$1"' _ || failed=1

# 3. The promises' tests.
promises_test() { "$(swift build --package-path "$out/$1/promises" --show-bin-path)/PromisesPromises"; }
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
app="$(swift build --package-path "$out/app" --show-bin-path)/App"
expected=$'first\n(x = 3, y = 5) 5 7\nfalse 2 true'
actual=$("$app")
if [ "$actual" = "$expected" ]; then
  echo "✓ two programs that declare the same names build and run in one application"
else
  echo "✗ the application prints $actual, not $expected" >&2
  failed=1
fi
outside() {
  # In a shell of its own, whose report of the trap is not shown.
  if bash -c '"$0" "$1" > /dev/null 2> "$2"; exit $?' "$app" "$1" "$out/outside.txt" 2> /dev/null; then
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
echo "swift build accepts every program, and each records the calls buttermilk-reference records"
