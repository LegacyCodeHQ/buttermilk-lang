// The TypeScript target (notebook: targets/typescript): for every example, the
// IR `buttermilk ir` writes, turned into TypeScript by buttermilk-ts, passes
// `tsc --strict`, and running it with Node prints
// exactly what `buttermilk-reference` prints, the Lean evaluator running `main`,
// and exits with the same code. The Lean evaluator is the language, so a
// difference is the transpiler's to fix.
//
// Usage: node check.mjs <path to buttermilk> <path to buttermilk-reference>

import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";

const run = promisify(execFile);
const here = new URL(".", import.meta.url).pathname;
const examplesDir = join(here, "..", "conformance", "examples");
// tsc from this project's `typescript`, wherever npm installed it.
const require = createRequire(import.meta.url);
const typescript = join(require.resolve("typescript/package.json"), "..");
const tsc = join(typescript, require("typescript/package.json").bin.tsc);
const [buttermilk, reference] = process.argv.slice(2);
if (!buttermilk || !reference) {
  console.error("usage: node check.mjs <path to buttermilk> <path to buttermilk-reference>");
  process.exit(2);
}

// What a program prints, and its exit code, whether or not it exits with 0.
async function outcome(file, args) {
  try {
    const { stdout } = await run(file, args);
    return { stdout, code: 0 };
  } catch (e) {
    if (typeof e.code !== "number") throw e;
    return { stdout: e.stdout, code: e.code };
  }
}

const examples = readdirSync(examplesDir).filter((f) => f.endsWith(".bm")).sort();
const out = mkdtempSync(join(tmpdir(), "buttermilk-ts-"));
let failed = 0;

try {
  const programs = [];
  for (const example of examples) {
    const path = join(examplesDir, example);
    const ir = join(out, example.replace(/\.bm$/, ".json"));
    const program = join(out, example.replace(/\.bm$/, ".ts"));
    writeFileSync(ir, (await run(buttermilk, ["ir", path])).stdout);
    writeFileSync(program, (await run(process.execPath, [join(here, "buttermilk-ts.ts"), ir])).stdout);
    programs.push({ example, path, program });
  }

  // Every program type-checks, with the strictest settings.
  try {
    await run(tsc, ["--noEmit", "--strict", "--target", "es2022", "--module", "nodenext",
      ...programs.map((p) => p.program)]);
    await run(tsc, ["--noEmit", "--strict", "--target", "esnext", "--module", "nodenext",
      "--types", "node", "--allowImportingTsExtensions", join(here, "buttermilk-ts.ts")]);
  } catch (e) {
    console.error(`tsc refused the generated TypeScript:\n${e.stdout}${e.stderr}`);
    failed++;
  }

  // Every program prints what the Lean evaluator gives, and exits with its code.
  for (const { example, path, program } of programs) {
    const expected = await outcome(reference, [path]);
    const actual = await outcome(process.execPath, [program]);
    if (actual.stdout === expected.stdout && actual.code === expected.code) {
      console.log(`✓ ${example} (exit ${actual.code})`);
    } else {
      console.error(`✗ ${example}\n--- buttermilk-reference (exit ${expected.code})\n${expected.stdout}` +
        `--- node (exit ${actual.code})\n${actual.stdout}`);
      failed++;
    }
  }
} finally {
  rmSync(out, { recursive: true, force: true });
}

if (failed > 0) process.exit(1);
console.log(`node and buttermilk-reference agree on ${examples.length} examples, and tsc accepts them`);
