const assert = require("node:assert/strict");
const { test } = require("node:test");
const Parser = require("tree-sitter");
const buttermilk = require("@legacycodehq/tree-sitter-buttermilk");

test("the Node binding reads a Buttermilk declaration", () => {
  const parser = new Parser();
  parser.setLanguage(buttermilk);

  const tree = parser.parse("type Meters: u8\n");
  assert.equal(tree.rootNode.hasError, false);
  assert.equal(tree.rootNode.firstNamedChild.type, "type_decl");
});
