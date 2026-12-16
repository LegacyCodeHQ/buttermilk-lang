// Copy into dist what the extension runs: the tree-sitter runtime, the grammar
// built to WebAssembly, and its highlighting queries. Run `npm run
// tree-sitter:wasm` first.

import { copyFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";

const here = new URL("..", import.meta.url).pathname;
const root = join(here, "..", "..");
const dist = join(here, "dist");
mkdirSync(dist, { recursive: true });
for (const [from, to] of [
  ["node_modules/web-tree-sitter/web-tree-sitter.cjs", "web-tree-sitter.cjs"],
  ["node_modules/web-tree-sitter/web-tree-sitter.wasm", "web-tree-sitter.wasm"],
  ["tree-sitter-buttermilk/tree-sitter-buttermilk.wasm", "tree-sitter-buttermilk.wasm"],
  ["tree-sitter-buttermilk/queries/highlights.scm", "highlights.scm"],
]) {
  copyFileSync(join(root, from), join(dist, to));
}
