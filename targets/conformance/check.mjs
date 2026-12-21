// The IR contract (notebook: targets/ir): for every example, what `buttermilk ir`
// writes matches targets/ir.schema.json. Each target reads only what the schema
// allows, so a target can rely on it.
//
// Usage: node check.mjs <path to buttermilk>

import { execFile } from "node:child_process";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { promisify } from "node:util";
import Ajv from "ajv/dist/2020.js";

const run = promisify(execFile);
const here = new URL(".", import.meta.url).pathname;
const buttermilk = process.argv[2];
if (!buttermilk) {
  console.error("usage: node check.mjs <path to buttermilk>");
  process.exit(2);
}

const schema = JSON.parse(readFileSync(join(here, "..", "ir.schema.json"), "utf8"));
const validate = new Ajv({ allErrors: true, strict: true, strictRequired: false }).compile(schema);
const examples = ["examples", "Reporter", "failures"].flatMap((folder) =>
  readdirSync(join(here, folder)).filter((file) => file.endsWith(".bm")).sort()
    .map((file) => join(folder, file)));
let failed = 0;

for (const example of examples) {
  const { stdout } = await run(buttermilk, ["ir", join(here, example)]);
  const ir = JSON.parse(stdout);
  if (validate(ir)) {
    console.log(`✓ ${example}`);
  } else {
    console.error(`✗ ${example}: its IR does not match the schema`);
    for (const e of validate.errors) console.error(`  ${e.instancePath || "/"} ${e.message}`);
    failed++;
  }
}

if (failed > 0) process.exit(1);
console.log(`the IR of all ${examples.length} examples matches the schema`);
