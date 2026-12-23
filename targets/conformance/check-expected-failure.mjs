import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { basename } from "node:path";

const [reference, fixture, executable, ...args] = process.argv.slice(2);
const name = basename(fixture);
const zeroDivisor = {
  test: "rejectsZeroDivisor", call: "quotient(1, 0)",
  diagnostic: /division by zero|divide by zero|\/ by zero/i,
};
const expectedFailures = new Map([
  ["reversed_range.bm", {
    test: "rejectsReversedRange", call: "visitRange(4, 2)",
    diagnostic: /line 9, column 26: cannot create range: start 4 is greater than end 2\r?$/m,
  }],
  ["division_by_zero_int.bm", zeroDivisor],
  ["division_by_zero_long.bm", zeroDivisor],
]);
const failure = expectedFailures.get(name);
assert.ok(failure, `missing expected runtime failure for ${name}`);

function run(command, args) {
  const result = spawnSync(command, args, { encoding: "utf8", timeout: 10_000 });
  if (result.error) throw result.error;
  return result;
}

const expected = run(reference, [fixture]);
assert.equal(expected.status, 1, expected.stderr);
assert.equal(expected.stdout, "");
assert.equal(expected.stderr.trim(), `error: the test \`${failure.test}\` does not run`);

const actual = run(executable, args);
// Swift stops with a trap, which is a signal, where the others exit with a code.
assert.ok(actual.status > 0 || ["SIGTRAP", "SIGILL"].includes(actual.signal), "the generated program must stop with an error");
assert.equal(actual.stdout, `test ${failure.test}\n  ${failure.call}\n`);
assert.match(actual.stderr, failure.diagnostic);
console.log(`✓ failures/${name}`);
