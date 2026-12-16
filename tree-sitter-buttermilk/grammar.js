/**
 * The tree-sitter grammar for Buttermilk. It follows the Lean reader, which is the
 * language: lean/ButtermilkText/Lex.lean for the words and punctuation, and the
 * grammar at the top of lean/ButtermilkText/Grammar.lean for the declarations
 * (notebook: reference/tree-sitter). `make check` tests that the two read the
 * same texts.
 */

// Lean's Char.isWhitespace: a space, a tab, a carriage return or a line feed.
const WHITESPACE = /[ \t\r\n]/;

export default grammar({
  name: "buttermilk",

  extras: () => [WHITESPACE],

  // Keywords are words, so a word that only starts with one, such as `typed`, is a name.
  word: ($) => $.name,

  // No name may be a keyword, wherever it is.
  reserved: {
    global: () => ["type"],
  },

  rules: {
    // file = { decl }
    file: ($) => repeat($._decl),

    _decl: ($) => $.type_decl,

    // decl = "type" name ":" body
    type_decl: ($) => seq("type", field("name", $.name), ":", field("body", $._body)),

    // body = name   -- a primitive
    _body: ($) => $.name,

    // A word: a run of characters that are not whitespace or punctuation.
    name: () => /[^ \t\r\n:,()|=]+/,
  },
});
