// The Zed extension against the grammar. Its highlighting, outline and bracket queries are
// copies of the grammar's, since Zed reads them from the extension: a copy that differs is
// an error. Zed builds the grammar at the commit extension.toml pins: a grammar
// changed since is drift, reported and not an error, like the grammar's drift
// from Lean.

import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { join } from "node:path";

const here = new URL(".", import.meta.url).pathname;
const root = join(here, "..", "..");
const read = (path) => readFileSync(join(root, path), "utf8");

for (const query of ["highlights.scm", "outline.scm", "brackets.scm"]) {
  const copy = `editors/zed/languages/buttermilk/${query}`;
  const source = `tree-sitter-buttermilk/queries/${query}`;
  if (read(copy) !== read(source)) {
    console.error(`error: ${copy} differs from ${source}; copy it: cp ${source} ${copy}`);
    process.exit(1);
  }
}

const pin = read("editors/zed/extension.toml").match(/^commit = "(\w+)"/m)?.[1];
const git = (...args) => execFileSync("git", args, { cwd: root, encoding: "utf8" }).trim();
try {
  git("cat-file", "-e", `${pin}^{commit}`);
} catch {
  console.log(`zed: cannot see the pinned commit ${pin} in this clone, so its drift is not checked`);
  process.exit(0);
}
const changed = git("diff", "--name-only", pin, "HEAD", "--", "tree-sitter-buttermilk/src", "tree-sitter-buttermilk/queries");
if (changed) {
  console.log(`drift: the Zed extension pins the grammar at ${pin.slice(0, 7)}, and it has changed since:`);
  for (const file of changed.split("\n")) console.log(`  ${file}`);
  console.log("Pin a commit on main that has the change, in editors/zed/extension.toml.");
} else {
  console.log(`zed: the extension's grammar, at ${pin.slice(0, 7)}, is the current one`);
}
