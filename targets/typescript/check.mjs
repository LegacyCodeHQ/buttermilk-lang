// The TypeScript target (notebook: targets/typescript): for every example,
// buttermilk-ts writes generated/ and agent/, and:
//
// 1. `tsc --strict` accepts them, with the check's own implementation of each
//    contract the example declares, check/<contract>-impl.ts, in place of agent's
//    placeholder: it records each call, Console.print(3);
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
    writeFileSync(join(out, `${name}.json`), ir);
    await run(process.execPath, [join(here, "buttermilk-ts.ts"), join(out, `${name}.json`), dir]);
    for (const c of JSON.parse(ir).contracts) {
      copyFileSync(join(here, "check", implFile(c.name)), join(dir, "agent", implFile(c.name)));
    }
    const files = ["generated", "agent"].flatMap((folder) =>
      readdirSync(join(dir, folder)).map((f) => join(dir, folder, f)));
    programs.push({ example, path, program: join(dir, "agent", "main.ts"), files });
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
