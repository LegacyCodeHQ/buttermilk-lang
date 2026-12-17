// The extension's errors and formatting, from the real `buttermilk` command, so a
// change to what it prints fails here rather than in the editor.

import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { join } from "node:path";
import { test } from "node:test";

const { parseErrors, check, format } = createRequire(import.meta.url)("../src/buttermilk.cjs");
const executable = join(import.meta.dirname, "..", "..", "..", "lean", ".lake", "build", "bin", "buttermilk");

test("check gives each error with where it is and what to write", async () => {
  const errors = await check(executable, "type celsius: int\nlet x: Point = 1\n");
  assert.deepEqual(
    errors.map((e) => [e.code, e.line, e.column, e.length]),
    [
      ["T3", 1, 6, 1],
      ["V4", 2, 8, 5],
      ["U1", 1, 6, 7],
      ["U4", 2, 5, 1],
    ],
  );
  assert.ok(errors.every((e) => e.message && e.fix));
});

test("a reading error at the end of the file covers nothing", async () => {
  const [error] = await check(executable, "type A :");
  assert.deepEqual([error.code, error.line, error.column, error.length], ["P4", 1, 9, 0]);
});

test("a valid file has no errors", async () => {
  const text = "contract Console {\n  fn print(value: any): unit\n}\n\ntype Meters: int\nlet a: Meters = 1\n\n" +
    "entry fn main(): ExitCode needs { Console } {\n  Console.print(a)\n  return 0\n}\n";
  assert.deepEqual(await check(executable, text), []);
});

test("fmt lays the text out, and leaves text it cannot read alone", async () => {
  assert.equal(await format(executable, "type   Meters :int"), "type Meters: int\n");
  assert.equal(await format(executable, "type A :"), undefined);
});

test("a character within a word covers one character", () => {
  const [e] = parseErrors("error[T3]: bad\n  at 1:7\n  found: `é` in `Célsius`\n  write: x");
  assert.deepEqual([e.line, e.column, e.length], [1, 7, 1]);
});
