// The TypeScript target (notebook: targets/typescript): for every example,
// buttermilk-ts writes the program twice, in normal mode and in test mode, and:
//
// 1. the two are the same before the console (`// The console main is given.`);
// 2. `tsc --strict` accepts both;
// 3. test mode, run with Node, prints exactly what `buttermilk-reference` prints,
//    the Lean evaluator running `main`, and exits with the same code;
// 4. normal mode prints what expected/<example>.out holds, Node's own format, and
//    exits with the reference's code.
//
// The Lean evaluator is the language, so a difference is the transpiler's to fix.
//
// Usage: node check.mjs <path to buttermilk> <path to buttermilk-reference>

import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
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

const MARKER = "// The console main is given.";
const before = (text) => text.slice(0, text.indexOf(MARKER));

try {
  const programs = [];
  for (const example of examples) {
    const name = example.replace(/\.bm$/, "");
    const path = join(examplesDir, example);
    const ir = join(out, `${name}.json`);
    writeFileSync(ir, (await run(buttermilk, ["ir", path])).stdout);
    const modes = {};
    for (const mode of ["native", "test"]) {
      mkdirSync(join(out, mode), { recursive: true });
      const args = [join(here, "buttermilk-ts.ts"), ...(mode === "test" ? ["--test"] : []), ir];
      modes[mode] = join(out, mode, `${name}.ts`);
      writeFileSync(modes[mode], (await run(process.execPath, args)).stdout);
    }
    programs.push({ example, name, path, ...modes });
  }

  // Every program, in both modes, type-checks with the strictest settings.
  try {
    await run(tsc, ["--noEmit", "--strict", "--target", "es2022", "--module", "nodenext",
      ...programs.flatMap((p) => [p.native, p.test])]);
    await run(tsc, ["--noEmit", "--strict", "--target", "esnext", "--module", "nodenext",
      "--types", "node", "--allowImportingTsExtensions", join(here, "buttermilk-ts.ts")]);
  } catch (e) {
    console.error(`tsc refused the generated TypeScript:\n${e.stdout}${e.stderr}`);
    failed++;
  }

  for (const { example, name, path, native, test } of programs) {
    // The two modes are the same program until the console.
    const nativeText = readFileSync(native, "utf8");
    if (!nativeText.includes(MARKER) || before(nativeText) !== before(readFileSync(test, "utf8"))) {
      console.error(`✗ ${example}: normal and test mode differ before the console`);
      failed++;
      continue;
    }
    const expected = await outcome(reference, [path]);
    const tested = await outcome(process.execPath, [test]);
    const normal = await outcome(process.execPath, [native]);
    const snapshot = join(here, "expected", `${name}.out`);
    let saved = null;
    try { saved = readFileSync(snapshot, "utf8"); } catch {}
    if (tested.stdout !== expected.stdout || tested.code !== expected.code) {
      console.error(`✗ ${example}: test mode differs from buttermilk-reference\n` +
        `--- buttermilk-reference (exit ${expected.code})\n${expected.stdout}` +
        `--- test mode (exit ${tested.code})\n${tested.stdout}`);
      failed++;
    } else if (normal.stdout !== saved || normal.code !== expected.code) {
      console.error(`✗ ${example}: normal mode differs from expected/${name}.out\n` +
        `--- expected/${name}.out (exit ${expected.code})\n${saved ?? "(missing)\n"}` +
        `--- normal mode (exit ${normal.code})\n${normal.stdout}`);
      failed++;
    } else {
      console.log(`✓ ${example} (exit ${expected.code})`);
    }
  }
} finally {
  rmSync(out, { recursive: true, force: true });
}

if (failed > 0) process.exit(1);
console.log(`tsc accepts every program; on ${examples.length} examples, test mode agrees with buttermilk-reference, and normal mode with expected/`);
