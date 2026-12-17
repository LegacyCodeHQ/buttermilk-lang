// The editor's settings follow the grammar.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const config = JSON.parse(readFileSync(new URL("../language-configuration.json", import.meta.url), "utf8"));
const grammar = readFileSync(new URL("../../../tree-sitter-buttermilk/grammar.js", import.meta.url), "utf8");

test("a word, for double-click and word moves, is a name as the grammar reads it", () => {
  const name = grammar.match(/name: \(\) => \/(.*)\/,/)[1];
  const pattern = new RegExp(`^${config.wordPattern}$`);
  const grammarName = new RegExp(`^${name}$`);
  for (const text of ["total", "Meters", "é", "12a", "list", "a<b", "x]", "[x", "a{", "say\"", "a b", "p.x", "a+b"]) {
    assert.equal(pattern.test(text), grammarName.test(text), text);
  }
});
