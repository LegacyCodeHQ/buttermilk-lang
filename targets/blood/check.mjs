import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { generate } from "./generate.mjs";

const [buttermilk, reference] = process.argv.slice(2);
const readIR = path => JSON.parse(execFileSync(buttermilk, ["ir", path], { encoding: "utf8" }));
const ir = readIR("targets/blood/example.bm");

// A public entry can pass a local integer to a private helper.
const output = generate(ir);
assert.equal(output, `@derive(Copy)
pub struct BmCount {
    pub value: i32,
}

priv fn bm_identity(bm_n: BmCount) -> BmCount {
    bm_n
}

pub fn bm_run() -> BmCount {
    let bm_answer: BmCount = BmCount { value: 42 }
    bm_identity(bm_answer)
}
`);

// Reject unknown versions, representations and effects before emitting a library.
assert.throws(() => generate({ ...ir, version: "future" }), /version/);
assert.throws(() => generate({ ...ir, types: [{ name: "Text", stored: "string" }] }), /type Text/);
assert.throws(() => generate({ ...ir, contracts: [{ name: "Console" }] }), /platform contracts/);
ir.functions[1].needs.push("Console");
assert.throws(() => generate(ir), /needs/);

const stockPath = "targets/conformance/examples/stock.bm";
const stock = generate(readIR(stockPath));
assert.match(stock, /@overflow\(wrap\)/);
assert.match(stock, /bmop_subtract_BmStock\(bm_stock, BmStock \{ value: 1 \}\)/);

const defaultsPath = "targets/blood/defaults.bm";
const defaults = generate(readIR(defaultsPath));
assert.match(defaults, /pub struct BmCounters/);
assert.match(defaults, /bm_total: bmvalue_defaultCount\(\)/);
assert.match(defaults, /bmvalue_defaults\(\)\)\.bm_reserved/);

// Compile and execute both generated programs against the Lean reference.
let version;
try {
  version = execFileSync("blood", ["--version"], { encoding: "utf8" }).trim();
} catch (error) {
  if (error.code !== "ENOENT") throw error;
  console.error("Blood 0.0.19 is required on PATH. See targets/blood/README.md.");
  process.exit(1);
}
assert.match(version, /^blood 0\.0\.19(?: |$)/, `Expected Blood 0.0.19, found ${version}`);
const transcript = execFileSync(reference, [stockPath], { encoding: "utf8" });
const sale = /^test sale\n  run\(\)\n  returns (-?\d+)\n?$/.exec(transcript);
assert.ok(sale, `Unexpected Lean reference output: ${transcript}`);
const expected = Number(sale[1]);
const defaultsTranscript = execFileSync(reference, [defaultsPath], { encoding: "utf8" });
const availability = /^test defaultAvailability\n  available\(\)\n  returns (-?\d+)\n?$/.exec(defaultsTranscript);
assert.ok(availability, `Unexpected Lean reference output: ${defaultsTranscript}`);
const expectedAvailability = Number(availability[1]);

const root = mkdtempSync(join(tmpdir(), "buttermilk-"));
const cwd = join(root, "sample");
try {
  execFileSync("blood", ["new", cwd], { stdio: "inherit" });
  writeFileSync(join(cwd, "main.blood"), `namespace sample

${stock}
${defaults}
pub fn main() -> u8 {
  if bm_run().value == ${expected} && bm_available().value == ${expectedAvailability} { 0 } else { 1 }
}

test "stock sale agrees with Lean" {
  assert bm_run().value == ${expected}
}

test "immutable record defaults agree with Lean" {
  assert bm_available().value == ${expectedAvailability}
}

test "stock subtraction wraps at the i32 boundary" {
  let result = bmop_subtract_BmStock(BmStock { value: -2147483648 }, BmStock { value: 1 })
  assert result.value == 2147483647
}
`);
  for (const command of ["test", "check", "lint", "run"]) {
    execFileSync("blood", [command], { cwd, stdio: "inherit" });
  }
} finally {
  rmSync(root, { recursive: true, force: true });
}
