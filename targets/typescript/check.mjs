// The TypeScript target (notebook: targets/typescript): for every example,
// buttermilk-ts writes buttermilk.ts, and:
//
// 1. `tsc --strict` accepts it with the check's own implementation of each contract
//    the example declares, check/<contract>-impl.ts, which records each call:
//    Console.print(3);
// 2. run with Node, with `exit N` added at the end, it is exactly what
//    `buttermilk-reference` records, the Lean evaluator running `main`.
//
// The Lean evaluator is the language, so a difference is the transpiler's to fix.
//
// Usage: node check.mjs <path to buttermilk> <path to buttermilk-reference>

import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { copyFileSync, mkdirSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";
import { implFile } from "./buttermilk-ts.ts";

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
    const name = example.replace(/\.bm$/, "");
    const path = join(examplesDir, example);
    const dir = join(out, name);
    mkdirSync(dir, { recursive: true });
    // A project of ES modules, as Node runs `.ts` files.
    writeFileSync(join(dir, "package.json"), '{ "type": "module" }\n');
    const ir = (await run(buttermilk, ["ir", path])).stdout;
    const program = join(dir, "buttermilk.ts");
    writeFileSync(join(dir, "ir.json"), ir);
    writeFileSync(program, (await run(process.execPath, [join(here, "buttermilk-ts.ts"), join(dir, "ir.json")])).stdout);
    const impls = JSON.parse(ir).contracts.map((c) => {
      const file = join(dir, implFile(c.name));
      copyFileSync(join(here, "check", implFile(c.name)), file);
      return file;
    });
    programs.push({ example, path, program, files: [program, ...impls] });
  }

  // Every program, with its implementations, type-checks with the strictest settings,
  // as Node runs it: imports end in .ts, and types are imported as types.
  try {
    for (const { files } of programs) {
      await run(tsc, ["--noEmit", "--strict", "--target", "es2022", "--module", "nodenext",
        "--allowImportingTsExtensions", "--verbatimModuleSyntax", ...files]);
    }
    await run(tsc, ["--noEmit", "--strict", "--target", "esnext", "--module", "nodenext",
      "--types", "node", "--allowImportingTsExtensions", join(here, "buttermilk-ts.ts")]);
  } catch (e) {
    console.error(`tsc refused the generated TypeScript:\n${e.stdout}${e.stderr}`);
    failed++;
  }

  for (const { example, path, program } of programs) {
    const expected = await outcome(reference, [path]);
    const actual = await outcome(process.execPath, [program]);
    const recorded = `${actual.stdout}exit ${actual.code}\n`;
    if (recorded !== expected.stdout) {
      console.error(`✗ ${example}: TypeScript differs from buttermilk-reference\n` +
        `--- buttermilk-reference\n${expected.stdout}--- TypeScript\n${recorded}`);
      failed++;
    } else {
      console.log(`✓ ${example}`);
    }
  }
} finally {
  rmSync(out, { recursive: true, force: true });
}

if (failed > 0) process.exit(1);
console.log(`tsc accepts every program; on ${examples.length} examples, each records the calls buttermilk-reference records`);
