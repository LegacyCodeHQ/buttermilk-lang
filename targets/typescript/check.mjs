// The TypeScript target (notebook: targets/typescript): for every example, what
// `buttermilk ts` writes passes `tsc --strict`, and running it with Node prints
// exactly what `buttermilk eval` gives, the Lean evaluator's results. The Lean
// evaluator is the language, so a difference is the transpiler's to fix.
//
// Usage: node check.mjs <path to the buttermilk executable>

import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";

const run = promisify(execFile);
const here = new URL(".", import.meta.url).pathname;
// tsc from this project's `typescript`, wherever npm installed it.
const require = createRequire(import.meta.url);
const typescript = join(require.resolve("typescript/package.json"), "..");
const tsc = join(typescript, require("typescript/package.json").bin.tsc);
const buttermilk = process.argv[2];
if (!buttermilk) {
  console.error("usage: node check.mjs <path to the buttermilk executable>");
  process.exit(2);
}

const examples = readdirSync(join(here, "examples")).filter((f) => f.endsWith(".bm")).sort();
const out = mkdtempSync(join(tmpdir(), "buttermilk-ts-"));
let failed = 0;

try {
  const programs = [];
  for (const example of examples) {
    const path = join(here, "examples", example);
    const program = join(out, example.replace(/\.bm$/, ".ts"));
    writeFileSync(program, (await run(buttermilk, ["ts", path])).stdout);
    programs.push({ example, path, program });
  }

  // Every program type-checks, with the strictest settings.
  try {
    await run(tsc, ["--noEmit", "--strict", "--target", "es2022", "--module", "nodenext",
      ...programs.map((p) => p.program)]);
  } catch (e) {
    console.error(`tsc refused the generated TypeScript:\n${e.stdout}${e.stderr}`);
    failed++;
  }

  // Every program prints what the Lean evaluator gives.
  for (const { example, path, program } of programs) {
    const expected = (await run(buttermilk, ["eval", path])).stdout;
    const actual = (await run(process.execPath, [program])).stdout;
    if (actual === expected) {
      console.log(`✓ ${example}`);
    } else {
      console.error(`✗ ${example}\n--- buttermilk eval\n${expected}--- node\n${actual}`);
      failed++;
    }
  }
} finally {
  rmSync(out, { recursive: true, force: true });
}

if (failed > 0) process.exit(1);
console.log(`node and buttermilk eval agree on ${examples.length} examples, and tsc accepts them`);
