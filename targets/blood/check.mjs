import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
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
assert.throws(() => generate({ ...ir, types: [{ stored: "string" }] }), /type/);
ir.functions[1].needs.push("Console");
assert.throws(() => generate(ir), /needs/);

const stockPath = "targets/conformance/examples/stock.bm";
const stock = generate(readIR(stockPath));
assert.match(stock, /@overflow\(wrap\)/);
assert.match(stock, /bmop_subtract_BmStock\(bm_stock, BmStock \{ value: 1 \}\)/);

// With the pinned Blood SDK installed, compare the generated entry with Lean.
if (process.argv.includes("--run")) {
  const version = execFileSync("blood", ["--version"], { encoding: "utf8" });
  assert.match(version, /^blood 0\.0\.19\b/);
  const transcript = execFileSync(reference, [stockPath], { encoding: "utf8" });
  const sale = /^test sale\n  run\(\)\n  returns (-?\d+)\n?$/.exec(transcript);
  assert.ok(sale, `Unexpected Lean reference output: ${transcript}`);
  const expected = Number(sale[1]);

  const { mkdtempSync, writeFileSync, rmSync } = await import("node:fs");
  const { tmpdir } = await import("node:os");
  const { join } = await import("node:path");
  const root = mkdtempSync(join(tmpdir(), "buttermilk-"));
  const cwd = join(root, "sample");
  try {
    execFileSync("blood", ["new", cwd], { stdio: "inherit" });
    writeFileSync(join(cwd, "main.blood"), `namespace sample

${stock}
pub fn main() -> u8 {
    if bm_run().value == ${expected} { 0 } else { 1 }
}

test "stock sale agrees with Lean" {
    assert bm_run().value == ${expected}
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
}
