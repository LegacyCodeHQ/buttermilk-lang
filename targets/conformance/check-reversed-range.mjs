import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";

const [reference, fixture, executable, ...args] = process.argv.slice(2);

function run(command, args) {
  const result = spawnSync(command, args, { encoding: "utf8", timeout: 10_000 });
  if (result.error) throw result.error;
  return result;
}

const expected = run(reference, [fixture]);
assert.equal(expected.status, 1, expected.stderr);
assert.equal(expected.stdout, "");
assert.equal(expected.stderr.trim(), "error: the test `rejectsReversedRange` does not run");

const actual = run(executable, args);
assert.ok(actual.status > 0, "reversed endpoints must stop the generated program");
assert.equal(actual.stdout, "test rejectsReversedRange\n  visitRange(4, 2)\n",
  "the loop body must not run with reversed endpoints");
assert.match(actual.stderr, /line 9, column 26: cannot create range: start 4 is greater than end 2\r?$/m);
console.log("✓ failures/reversed_range.bm");
