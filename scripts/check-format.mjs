// Checks that every Buttermilk example in the repository is in the layout
// `buttermilk fmt` writes (notebook: reference/formatting): each tracked `.bm`
// file, and each `bm` block in a Markdown file. It changes nothing; it names each
// example that is not, with the command that formats it.
//
// Usage: node scripts/check-format.mjs <path to buttermilk>

import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";

const buttermilk = process.argv[2];
if (!buttermilk) {
  console.error("usage: node scripts/check-format.mjs <path to buttermilk>");
  process.exit(2);
}
const command = resolve(buttermilk);
const root = resolve(import.meta.dirname, "..");
const scratch = mkdtempSync(join(tmpdir(), "buttermilk-format-"));
const tracked = (pattern) =>
  execFileSync("git", ["ls-files", pattern], { cwd: root, encoding: "utf8" }).split("\n").filter(Boolean);

/** The text in the layout, or the reason it could not be formatted. A copy keeps
 * the file's name, which `fmt` checks (N1). */
function formatted(text, name) {
  const copy = join(scratch, name);
  writeFileSync(copy, text);
  try {
    execFileSync(command, ["fmt", copy], { stdio: ["ignore", "ignore", "pipe"] });
  } catch (e) {
    return { error: String(e.stderr ?? e.message).trim() };
  }
  return { text: readFileSync(copy, "utf8") };
}

const problems = [];
let checked = 0;

for (const file of tracked("*.bm")) {
  checked++;
  const text = readFileSync(join(root, file), "utf8");
  const result = formatted(text, basename(file));
  if (result.error) problems.push(`${file}: does not format: ${result.error}`);
  else if (result.text !== text) problems.push(`${file}: not formatted; run: buttermilk fmt ${file}`);
}

for (const file of tracked("*.md")) {
  const text = readFileSync(join(root, file), "utf8");
  for (const match of text.matchAll(/^```bm\n([\s\S]*?)^```/gm)) {
    checked++;
    const line = text.slice(0, match.index).split("\n").length;
    const result = formatted(match[1], "block.bm");
    if (result.error) problems.push(`${file}:${line}: the bm block does not format: ${result.error}`);
    else if (result.text !== match[1]) {
      problems.push(`${file}:${line}: the bm block is not formatted; write it as buttermilk fmt does`);
    }
  }
}

rmSync(scratch, { recursive: true, force: true });
if (problems.length > 0) {
  for (const p of problems) console.error(`✗ ${p}`);
  console.error(`${problems.length} of ${checked} examples are not formatted`);
  process.exit(1);
}
console.log(`all ${checked} examples are formatted`);
