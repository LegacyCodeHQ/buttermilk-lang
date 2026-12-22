// The TypeScript target (notebook: targets/typescript): for every example,
// buttermilk-ts writes generated/, tests/ and agent/, and:
//
// 1. `tsc --strict` accepts generated/ with tests/, and generated/ with agent/'s
//    placeholders;
// 2. tests/run.ts, run with Node, prints exactly what `buttermilk-reference`
//    records, each test's record, and exits as it does;
// 3. for an example whose platform promises something, tests/promises.ts passes
//    with promises/<example>/kept/'s implementation, and reports exactly
//    promises/<example>/broken.txt with promises/<example>/broken/'s.
//
// The Lean evaluator is the language, so a difference is the transpiler's to fix.
//
// Usage: node check.mjs <path to buttermilk> <path to buttermilk-reference> [path to buttermilk-lease-match-check]

import { execFile } from "node:child_process";
import { createRequire } from "node:module";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { promisify } from "node:util";
import { checkControlFlow, checkMatches } from "./match-check.mjs";

const run = promisify(execFile);
const here = new URL(".", import.meta.url).pathname;
const conformance = join(here, "..", "conformance");
// tsc from this project's `typescript`, wherever npm installed it.
const require = createRequire(import.meta.url);
const typescript = join(require.resolve("typescript/package.json"), "..");
const tsc = join(typescript, require("typescript/package.json").bin.tsc);
const [buttermilk, reference, leaseCheck = join(here, "../../lean/.lake/build/bin/buttermilk-lease-match-check")] = process.argv.slice(2);
if (!buttermilk || !reference) {
  console.error("usage: node check.mjs <path to buttermilk> <path to buttermilk-reference> [path to buttermilk-lease-match-check]");
  process.exit(2);
}

// What a program prints, and its exit code, whether or not it exits with 0.
async function outcome(file, args) {
  try {
    const { stdout, stderr } = await run(file, args);
    return { stdout, stderr, code: 0 };
  } catch (e) {
    if (typeof e.code !== "number") throw e;
    return { stdout: e.stdout, stderr: e.stderr, code: e.code };
  }
}

const examples = ["examples", "Reporter", "failures"].flatMap((folder) =>
  readdirSync(join(conformance, folder)).filter((file) => file.endsWith(".bm")).sort()
    .map((file) => join(folder, file)));
const out = mkdtempSync(join(tmpdir(), "buttermilk-ts-"));
let failed = 0;
let checkedMatches = 0;
let checkedControlFlow = 0;
const requiredControlFlow = new Map([
  [join("Reporter", "backfill_pages.bm"), ["afterWrite", "afterPublish", "fold:runBackfillPages"]],
  [join("Reporter", "deduplicate_commits.bm"), ["module:deduplicate_commits"]],
  [join("Reporter", "activity_days.bm"), ["module:activity_days"]],
  [join("Reporter", "calendar_activity.bm"), ["module:calendar_activity"]],
  [join("Reporter", "filter_commit_history.bm"), ["module:filter_commit_history"]],
  [join("Reporter", "read_activity.bm"), ["module:read_activity"]],
  [join("Reporter", "repository_activity.bm"), ["module:repository_activity"]],
  [join("Reporter", "utc_day.bm"), ["module:utc_day"]],
  [join("Reporter", "finish_import.bm"), ["module:finish_import"]],
  [join("Reporter", "import_checkpoint.bm"), ["module:import_checkpoint"]],
  // The module check covers liveLease and the leaseValidity helper it calls.
  [join("Reporter", "import_lease.bm"), ["module:import_lease"]],
  [join("Reporter", "import_lifecycle.bm"), ["module:import_lifecycle"]],
  [join("Reporter", "page_retry.bm"), ["module:page_retry"]],
  [join("Reporter", "complete_refresh.bm"), ["module:complete_refresh"]],
  [join("Reporter", "guarded_retry.bm"), ["module:guarded_retry"]],
  [join("Reporter", "plan_refresh.bm"), ["module:plan_refresh"]],
  [join("Reporter", "recovery_policy.bm"), ["module:recovery_policy"]],
  [join("Reporter", "refresh_schedule.bm"), ["module:refresh_schedule"]],
  [join("Reporter", "retry_deadline.bm"), ["module:retry_deadline"]],
  [join("Reporter", "sort_commits.bm"), ["fold:sortCommits"]],
  [join("Reporter", "installation_access.bm"), ["module:installation_access"]],
  [join("Reporter", "repository_onboarding.bm"), ["module:repository_onboarding"]],
  [join("Reporter", "work_eligibility.bm"), ["module:work_eligibility"]],
  [join("Reporter", "worker_dispatch.bm"), ["module:worker_dispatch"]],
  [join("examples", "division.bm"), ["module:division"]],
  [join("examples", "conversions.bm"), ["module:conversions"]],
  [join("examples", "minutes.bm"), ["module:minutes"]],
  [join("examples", "folds.bm"), ["fold:trace", "fold:addRange", "fold:traceRange", "fold:last", "fold:advanceRange"]],
]);
const requiredMatches = new Map([
  [join("examples", "lease_match.bm"), "readLease"],
  [join("examples", "delivery_match.bm"), "deliveryText"],
]);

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
    try {
      const program = JSON.parse(ir);
      const readGenerated = (file) => readFileSync(join(dir, "generated", file), "utf8");
      const checked = checkMatches(program, readGenerated);
      const controlFlow = requiredControlFlow.get(example);
      if (controlFlow) checkedControlFlow += checkControlFlow(program, readGenerated, controlFlow).length;
      const required = requiredMatches.get(example);
      if (required && !checked.includes(required)) throw new Error(`required match ${required} was outside checker coverage`);
      checkedMatches += checked.length;
    } catch (error) {
      console.error(`✗ ${example}: ${error.message}`);
      failed++;
    }
    if (example === join("examples", "lease_match.bm")) {
      const checked = await outcome(leaseCheck, ["typescript", join(dir, "generated")]);
      if (checked.code !== 0) {
        console.error(`✗ ${example}: emitted TypeScript differs from the Lean match model`);
        failed++;
      }
    }
    const files = (folders) => folders.flatMap((folder) =>
      readdirSync(join(dir, folder)).map((f) => join(dir, folder, f)));
    const promises = join(dir, "tests", "promises.ts");
    const promised = existsSync(promises);
    programs.push({ example, path, dir, name, program: join(dir, "tests", "run.ts"), promised,
      builds: [files(["generated"]).concat(join(dir, "tests", "run.ts")), files(["generated", "agent"]),
        ...(promised ? [files(["generated", "agent"]).concat(promises)] : [])] });
  }

  for (const example of [...requiredMatches.keys(), ...requiredControlFlow.keys()]) {
    if (!examples.includes(example)) {
      console.error(`✗ ${example}: missing required control flow fixture`);
      failed++;
    }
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
    if (dirname(example) === "failures") {
      const check = await outcome(process.execPath,
        [join(conformance, "check-expected-failure.mjs"), reference, path, process.execPath, program]);
      process.stdout.write(check.stdout);
      process.stderr.write(check.stderr);
      if (check.code !== 0) failed++;
      continue;
    }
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

  // The promises' tests, against an implementation that keeps them and one that does not.
  for (const { example, dir, name, promised } of programs.filter((p) => p.promised)) {
    const fixtures = join(here, "promises", name.replace(/^examples\//, ""));
    const runWith = async (kind) => {
      for (const file of readdirSync(join(fixtures, kind))) copyFileSync(join(fixtures, kind, file), join(dir, "agent", file));
      return outcome(process.execPath, [join(dir, "tests", "promises.ts")]);
    };
    const kept = await runWith("kept");
    const broken = await runWith("broken");
    const expected = readFileSync(join(fixtures, "broken.txt"), "utf8");
    if (kept.code !== 0) {
      console.error(`✗ ${example}: the promises' tests fail an implementation that keeps them\n${kept.stdout}`);
      failed++;
    } else if (broken.code !== 1 || broken.stdout !== expected) {
      console.error(`✗ ${example}: the promises' tests do not report the broken implementation as expected\n` +
        `--- expected\n${expected}--- reported, exit ${broken.code}\n${broken.stdout}`);
      failed++;
    } else {
      console.log(`✓ ${example}: its promises hold for an implementation that keeps them, and one that breaks one is reported`);
    }
  }
} finally {
  rmSync(out, { recursive: true, force: true });
}

if (failed > 0) process.exit(1);
console.log(`checked ${checkedMatches} emitted TypeScript matches and ${checkedControlFlow} required control flow declarations against their IR`);
console.log(`tsc accepts every program; on ${examples.length} examples, each records the calls buttermilk-reference records`);
