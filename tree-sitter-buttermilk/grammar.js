/**
 * The tree-sitter grammar for Buttermilk. It follows the Lean reader, which is the
 * language: lean/ButtermilkText/Lex.lean for the words and punctuation, and the
 * grammar at the top of lean/ButtermilkText/Grammar.lean for the declarations
 * (notebook: reference/tree-sitter). `make check` tests that the two read the
 * same texts.
 */

// Lean's Char.isWhitespace: a space, a tab, a carriage return or a line feed.
const WHITESPACE = /[ \t\r\n]/;

// One or more of a rule, a comma between each two, and none after the last.
const commaSep1 = (rule) => seq(rule, repeat(seq(",", rule)));

export default grammar({
  name: "buttermilk",

  extras: () => [WHITESPACE],

  // Keywords are words, so a word that only starts with one, such as `typed`, is a name.
  word: ($) => $.name,

  // No name may be a keyword, wherever it is.
  reserved: {
    global: () => ["type", "let"],
  },

  rules: {
    // file = { decl }
    file: ($) => repeat($._decl),

    _decl: ($) => choice($.type_decl, $.value_decl),

    // decl = "type" name ":" body
    type_decl: ($) => seq("type", field("name", $.name), ":", field("body", $._body)),

    // body = name                       -- a primitive
    //      | "(" part { "," part } ")"   -- parts
    //      | choice { "|" choice }       -- choices
    // A name alone is a primitive; it is a choice when parts or `|` follow it.
    _body: ($) => choice($.name, $.parts, $.choices),

    choices: ($) =>
      choice(seq($.choice, repeat1(seq("|", $.choice))), alias($._choice_with_parts, $.choice)),

    // choice = name [ "(" part { "," part } ")" ]
    choice: ($) => seq(field("tag", $.name), optional(field("parts", $.parts))),

    _choice_with_parts: ($) => seq(field("tag", $.name), field("parts", $.parts)),

    // decl = "let" name ":" name "=" value
    value_decl: ($) =>
      seq("let", field("name", $.name), ":", field("type", $.name), "=", field("value", $._value)),

    // value = number | name [ "(" field { "," field } ")" ] | "(" field { "," field } ")"
    _value: ($) => choice($.number, $.tag_value, $.fields),

    tag_value: ($) => seq(field("tag", $.name), optional(field("fields", $.fields))),

    fields: ($) => seq("(", commaSep1($.field), ")"),

    // field = name "=" value
    field: ($) => seq(field("name", $.name), "=", field("value", $._value)),

    // A word of ASCII digits and nothing else; a longer word, such as `12a`, is a name.
    number: () => /[0-9]+/,

    parts: ($) => seq("(", commaSep1($.part), ")"),

    // part = name ":" name
    part: ($) => seq(field("name", $.name), ":", field("type", $.name)),

    // A word: a run of characters that are not whitespace or punctuation.
    name: () => /[^ \t\r\n:,()|=]+/,
  },
});
