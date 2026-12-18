// Copy into dist what the extension runs: the tree-sitter runtime, the grammar
// built to WebAssembly, and its highlighting queries. `npm run build` builds the
// grammar first.

import { copyFileSync, mkdirSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";

const here = new URL("..", import.meta.url).pathname;
const root = join(here, "..", "..");
const dist = join(here, "dist");
mkdirSync(dist, { recursive: true });
// web-tree-sitter from this project's dependencies, wherever npm installed it.
const runtime = dirname(createRequire(import.meta.url).resolve("web-tree-sitter/web-tree-sitter.wasm"));
for (const [from, to] of [
  [join(runtime, "web-tree-sitter.cjs"), "web-tree-sitter.cjs"],
  [join(runtime, "web-tree-sitter.wasm"), "web-tree-sitter.wasm"],
  [join(runtime, "LICENSE"), "web-tree-sitter.LICENSE"],
  [join(root, "tree-sitter-buttermilk/tree-sitter-buttermilk.wasm"), "tree-sitter-buttermilk.wasm"],
  [join(root, "tree-sitter-buttermilk/queries/highlights.scm"), "highlights.scm"],
  [join(root, "tree-sitter-buttermilk/LICENSE"), "tree-sitter-buttermilk.LICENSE"],
]) {
  copyFileSync(from, join(dist, to));
}
