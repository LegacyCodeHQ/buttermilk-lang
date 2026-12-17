// What each piece of a Buttermilk file is, from the tree-sitter grammar and its
// highlighting queries, as VS Code semantic tokens. Kept apart from the editor so
// that tests can run it with Node alone.

const { readFileSync } = require("node:fs");
const { join } = require("node:path");
const { Parser, Language, Query } = require("../dist/web-tree-sitter.cjs");

// The semantic token type, and modifiers, each highlighting capture is shown as.
const legend = {
  tokenTypes: [
    "keyword", "type", "enumMember", "property", "variable", "parameter", "number", "operator",
    "function", "method", "namespace",
  ],
  tokenModifiers: ["declaration"],
};

const kinds = {
  keyword: ["keyword"],
  "type.definition": ["type", "declaration"],
  type: ["type"],
  constructor: ["enumMember"],
  property: ["property"],
  variable: ["variable", "declaration"],
  "variable.parameter.reference": ["parameter"],
  "variable.parameter": ["parameter", "declaration"],
  number: ["number"],
  operator: ["operator"],
  function: ["function", "declaration"],
  "function.method": ["method"],
  module: ["namespace"],
};

/** Load the grammar and its queries from `dist`. */
async function load(dist = join(__dirname, "..", "dist")) {
  await Parser.init({ locateFile: (file) => join(dist, file) });
  const language = await Language.load(join(dist, "tree-sitter-buttermilk.wasm"));
  const parser = new Parser();
  parser.setLanguage(language);
  const query = new Query(language, readFileSync(join(dist, "highlights.scm"), "utf8"));

  /** The tokens of a text: where each starts, as an offset, how long it is, and
   * what it is. Captures the legend has no type for, such as punctuation, are
   * left out; where captures overlap, such as `-5` and the `5` in it, the first
   * one found is kept, as editors take no tokens within tokens. */
  function tokens(text) {
    const tree = parser.parse(text);
    const found = [];
    for (const { name, node } of query.captures(tree.rootNode)) {
      const kind = kinds[name];
      const overlaps = found.some((t) => node.startIndex < t.offset + t.length && t.offset < node.endIndex);
      if (!kind || overlaps) continue;
      found.push({
        offset: node.startIndex,
        length: node.endIndex - node.startIndex,
        type: kind[0],
        modifiers: kind.slice(1),
      });
    }
    tree.delete();
    return found.sort((a, b) => a.offset - b.offset);
  }

  return { tokens };
}

module.exports = { legend, load };
