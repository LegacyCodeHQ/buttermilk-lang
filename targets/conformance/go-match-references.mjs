import { readFileSync } from "node:fs";
import { referenceGoMatches } from "./live-lease-check.mjs";

const [path, ...required] = process.argv.slice(2);
try {
  const program = JSON.parse(readFileSync(path, "utf8"));
  console.log(JSON.stringify(referenceGoMatches(program, required)));
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
