// The TypeScript target (notebook: targets/typescript): for every example,
// buttermilk-ts writes generated/, tests/ and agent/, and:
//
// 1. `tsc --strict` accepts generated/ with tests/, and generated/ with agent/'s
//    placeholders;
// 2. tests/run.ts, run with Node, prints exactly what `buttermilk-reference`
//    records, each test's record, and exits as it does.
//
// The Lean evaluator is the language, so a difference is the transpiler's to fix.
//
// Usage: node check.mjs <path to buttermilk> <path to buttermilk-reference>

import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { mkdirSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";

const run = promisify(execFile);
const here = new URL(".", import.meta.url).pathname;
const conformance = join(here, "..", "conformance");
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

const examples = ["examples", "Reporter"].flatMap((folder) =>
  readdirSync(join(conformance, folder)).filter((file) => file.endsWith(".bm")).sort()
    .map((file) => join(folder, file)));
const out = mkdtempSync(join(tmpdir(), "buttermilk-ts-"));
let failed = 0;

try {
  const programs = [];
  for (const example of examples) {
    const name = example.replace(/\.bm$/, "");
    const path = join(conformance, example);
    const dir = join(out, name);
    mkdirSync(dir, { recursive: true });
    // A project of ES modules, as Node runs `.ts` files.
    writeFileSync(join(dir, "package.json"), '{ "type": "module" }\n');
    const ir = (await run(buttermilk, ["ir", path])).stdout;
    const irPath = join(dir, "program.json");
    writeFileSync(irPath, ir);
    await run(process.execPath, [join(here, "buttermilk-ts.ts"), irPath, dir]);
    const files = (folders) => folders.flatMap((folder) =>
      readdirSync(join(dir, folder)).map((f) => join(dir, folder, f)));
    programs.push({ example, path, program: join(dir, "tests", "run.ts"),
      builds: [files(["generated", "tests"]), files(["generated", "agent"])] });
  }

  // Every program, with its implementations, type-checks with the strictest settings,
  // as Node runs it: imports end in .ts, and types are imported as types.
  try {
    for (const { builds } of programs) {
      for (const files of builds) {
        await run(tsc, ["--noEmit", "--strict", "--target", "es2022", "--module", "nodenext",
          "--allowImportingTsExtensions", "--verbatimModuleSyntax", ...files]);
      }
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
    if (recorded !== `${expected.stdout}exit ${expected.code}\n`) {
      console.error(`✗ ${example}: TypeScript differs from buttermilk-reference\n` +
        `--- buttermilk-reference\n${expected.stdout}exit ${expected.code}\n--- TypeScript\n${recorded}`);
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
