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

  // Where a `let` step's value starts, a word may be a call's target, a path's head
  // or a platform's name until `.name` and what follows it tell.
  conflicts: ($) => [
    // `(` before a value's parts or a condition's comparisons.
    [$._term, $.field],
    [$._term, $.decimal], [$._lead_term, $.decimal], [$.negative, $.decimal],
    // After `ensures`, a name starts a clause form or an expression.
    [$.postcondition, $._word],
    // `in` after a platform type's body starts its range, or the next `in type`.
    [$.platform_type],
    [$._lead_method_call, $._word], [$.ask_step, $._word], [$._arm_call_step, $._word],
    [$._lead_method_call, $._path_prefix], [$.method_call, $._path_prefix],
    // A dot can extend a path or method call, or start a range.
    [$._map_lookup_call, $._word],
    [$._term, $.method_call], [$._lead_term, $._lead_method_call],
    [$._term, $.removal_value], [$._compared, $.removal_value],
    [$._term, $.insertion_value], [$._compared, $.insertion_value],
    [$._compared, $.removal_value, $.insertion_value],
    [$._term, $.removal_value, $.insertion_value], [$.typed_count, $._word],
    [$._term, $.method_call, $._path_prefix],
    [$.method_call, $.path, $._path_prefix], [$._lead_method_call, $.path, $._path_prefix],
    [$._lead_term, $._path_prefix],
  ],

  // No name may be a keyword, wherever it is.
  reserved: {
    global: () => ["type", "let", "op", "fn", "needs", "return", "entry", "platform", "in", "out", "test", "returns", "import", "requires", "ensures", "match", "if", "else", "for", "with", "when", "and", "or", "promises", "assumes", "unwraps"],
  },

  rules: {
    // file = { import } { decl }   -- imports come before every declaration
    file: ($) => seq(repeat($.import_decl), repeat($._decl)),

    // import = "import" name { "." name } "{" name { "," name } "}"
    //   -- import shapes { Circle, area }, import std.lists { count }
    import_decl: ($) =>
      seq(
        "import",
        field("path", $.name),
        repeat(seq(".", field("path", $.name))),
        "{",
        commaSep1(field("name", $._word)),
        "}",
      ),

    _decl: ($) =>
      choice($.type_decl, $.platform_decl, $.value_decl, $.op_decl, $.fn_decl, $.test_decl),

    // decl = "type" name ":" body
    type_decl: ($) => seq("type", field("name", $.name), ":", field("body", $._body),
      optional(field("limits", $.limits))),

    // limits = "in" number "..<" number   -- after an integer or list: the values or lengths it holds
    limits: ($) => seq("in", field("from", choice($.number, $.negative)), ".", ".", "<",
      field("until", choice($.number, $.negative))),

    // decl = "platform" name "{" { platformItem } "}"
    platform_decl: ($) => seq("platform", field("name", $.name), field("body", $.platform_body)),

    platform_body: ($) => seq("{", repeat(choice($.platform_type, $.op_sig)), "}"),

    // platformItem = ( "in" | "out" | "in" "out" ) "type" name ":" body
    //              | opSig
    platform_type: ($) =>
      seq(
        field("direction", choice("in", "out", seq("in", "out"))),
        "type",
        field("name", $.name),
        ":",
        field("body", $._body),
        optional(field("limits", $.limits)),
      ),

    // body = name                       -- a primitive
    //      | "(" part { "," part } ")"   -- parts
    //      | choice { "|" choice }       -- choices
    // A name alone is a primitive; it is a choice when parts or `|` follow it.
    _body: ($) => choice($._body_word, $.list_type, $.map_type, $.range_type, $.predicate_type, $.parts, $.choices),

    // `list` is no keyword: where a body starts, it is the word `list` unless `<` follows.
    _body_word: ($) => choice($.name, alias("list", $.name), alias("set", $.name), alias("map", $.name), alias("range", $.name), alias("predicate", $.name)),

    // body = "list" "<" name ">" [ "+" ]   -- a list: zero or more, or with + one or more
    list_type: ($) =>
      seq(choice("list", "set"), "<", field("item", $.name), ">", optional(field("one_or_more", "+"))),

    map_type: ($) => seq("map", "<", field("key", $.name), ",", field("value", $.name), ">"),

    range_type: ($) => seq("range", "<", field("item", $.name), ">"),

    predicate_type: ($) => seq("predicate", "<", field("item", $.name), ">"),

    choices: ($) =>
      choice(seq($.choice, repeat1(seq("|", $.choice))), alias($._choice_with_parts, $.choice)),

    // choice = name [ "(" part { "," part } ")" ]
    choice: ($) => seq(field("tag", $._body_word), optional(field("parts", $.parts))),

    _choice_with_parts: ($) => seq(field("tag", $._body_word), field("parts", $.parts)),

    // decl = "let" name ":" name "=" value
    value_decl: ($) =>
      seq("let", field("name", $.name), ":", field("type", $.name), "=", field("value", $._value)),

    // decl = "op" name ":" granted { "," granted }                 -- short form
    //   granted = opSym | "first"
    //      | "op" name ":" opSym "(" name "," name ")" "=" value   -- defined form
    op_decl: ($) =>
      seq(
        "op",
        field("type", $.name),
        ":",
        choice(
          seq(field("operator", $._granted), repeat(seq(",", field("operator", $._granted)))),
          seq(field("operator", choice($._op_sym, "/", "*")), field("params", $.params), "=", field("body", $._value)),
        ),
      ),

    // decl = [ "entry" ] "fn" name "(" [ param { "," param } ] ")" ":" name [ needs ]
    //        [ "unwraps" name { "," name } ] [ "requires" predicate ] [ "ensures" predicate ]
    //        "{" { step } "return" value "}"
    fn_decl: ($) =>
      seq(
        optional(field("entry", "entry")),
        "fn",
        optional(field("receiver", $.receiver)),
        field("name", $.name),
        field("params", alias($._sig_params, $.params)),
        ":",
        field("result", $.name),
        optional(field("needs", $.needs)),
        optional(field("unwraps", $.unwraps)),
        repeat($.precondition),
        repeat($.postcondition),
        field("body", $.body),
      ),

    // The checker validates the subjects. Only the postcondition makes result special.
    // A field takes a sum (`.amount + tip`) or literal offsets (`.side - 1`): the
    // token after `+` tells them apart.
    precondition: ($) => seq("requires", field("subject", $.name),
      choice(
        seq(".", field("input_field", $.name),
          repeat(seq(".", field("input_field", $.name))),
          choice(
            seq(choice(seq("+", field("addend", $.name)), repeat($._clause_offset)),
              $._comparison, field("bound", $._clause_number)),
            seq(choice("==", "!="), field("bound", choice($.text, $.name, $.tag_value))),
          )),
        seq(repeat1($._clause_offset), $._comparison, field("bound", $._clause_number)),
        seq($._comparison, choice(field("bound", $._clause_number),
          seq(field("parameter", $.name), optional(seq(".", field("parameter_field", $.name)))))),
      )),
    // A result field equals an input field (`== money.currency`) or compares with a
    // literal (`>= 1`): the token after the comparison tells them apart. A guarantee
    // in a clause form of its own, or two expressions compared. Where both read, the
    // clause form is the reading.
    postcondition: ($) => choice(
      seq("ensures", field("subject", $.name),
        choice(
          seq(".", field("result_field", $.name), choice(
            seq("=", "=", field("bound", $.name), ".", field("input_field", $.name),
              optional(seq("+", field("addend", choice($.number, $.negative, $.name))))),
            seq(repeat($._clause_offset), $._comparison, field("bound", choice($.number, $.negative))),
          )),
          seq(repeat($._clause_offset), $._comparison,
            field("bound", choice($.number, $.negative, $.name))),
        )),
      prec.dynamic(-1, seq("ensures", $._claim_condition, optional(choice(
        seq("when", $._claim_condition),
        // The list whose every item the guarantee is about.
        seq("for", field("item", $.name), "in", field("collection", choice($.name, $.path)),
          optional(seq("when", $._claim_condition))),
      )))),
    ),
    // Comparisons of two expressions, joined by `and` and `or`; the checker reads
    // `and` as binding tighter.
    _claim_condition: ($) => seq($._claim_comparison, repeat(seq(choice("and", "or"), $._claim_comparison))),
    _claim_comparison: ($) => seq(field("left", $._arith_value), $._comparison, field("right", $._arith_value)),
    _comparison: () => choice(seq(choice(">", "<"), optional("=")), seq(choice("=", "!"), "=")),
    _clause_offset: ($) => seq(choice("+", "-"), $._clause_number),
    _clause_number: ($) => choice($.number, $.negative, $._not_a_number),

    // decl = "test" name "{" { line } "}"
    // line = "let" name ":" name "=" value
    //      | name "(" [ value { "," value } ] ")"   -- a call to an entry point
    test_decl: ($) => seq("test", field("name", $.name), field("body", alias($._test_body, $.body))),

    _test_body: ($) => seq("{", repeat(choice($.let_step, $.answer_step, $.run_step)), "}"),

    // line = name "." name "(" [ value { "," value } ] ")" "returns" value
    //   -- what an operation answers in the test: Users.find(7) returns (id = 7)
    answer_step: ($) =>
      seq(
        field("platform", alias($._upper_name, $.name)),
        ".",
        field("operation", $.name),
        "(",
        optional(commaSep1(field("argument", $._value))),
        ")",
        "returns",
        field("value", $._value),
      ),

    run_step: ($) =>
      seq(field("function", $._word), "(", optional(commaSep1(field("argument", $._value))), ")"),

    // opSig = "fn" name "(" [ param { "," param } ] ")" ":" name { promise } { assumption }
    op_sig: ($) =>
      seq(
        "fn",
        field("name", $.name),
        field("params", alias($._sig_params, $.params)),
        ":",
        field("result", $.name),
        repeat($.promise),
        repeat($.assumption),
      ),

    // What an operation promises, read through its platform's queries, and what it
    // assumes, which a reviewer verifies.
    promise: ($) => seq("promises", $._claim_condition),
    assumption: ($) => seq("assumes", field("text", $.text)),

    // receiver = "(" param ")"   -- the value a type's function is called on
    receiver: ($) => seq("(", $.param, ")"),

    _sig_params: ($) => seq("(", optional(commaSep1($.param)), ")"),

    // param = name ":" name
    param: ($) => seq(field("name", $.name), ":", field("type", $.name)),

    // The types whose stored numbers a function computes with; a conversion such
    // as `Minute(minute / length * length)` gives the result a type again. Lean
    // reads a conversion as a call, and so does the grammar.
    unwraps: ($) => seq("unwraps", commaSep1(field("type", $.name))),

    // needs = "needs" "{" name { "," name } "}"
    needs: ($) => seq("needs", "{", commaSep1($.name), "}"),

    body: ($) => seq("{", repeat($._step), $.return_step, "}"),

    // step = "let" name ":" name "=" value
    //      | name "." name "(" [ value { "," value } ] ")"   -- a call: Console.print(a)
    _step: ($) => choice($.let_step, $.ask_step, $.call_step),

    // A step's or test line's `let` whose value starts `Upper.word(` asks a platform
    // (ask_step); any other value, `price.doubled()` included, is its value.
    let_step: ($) =>
      seq("let", field("name", $.name), ":", field("type", $.name), "=", field("value", $._lead_value)),

    // step = "let" name ":" name "=" name "." name "(" [ value { "," value } ] ")"
    //   -- an operation that returns a value: let user: User = Users.find(id)
    ask_step: ($) =>
      seq(
        "let",
        field("name", $.name),
        ":",
        field("type", $.name),
        "=",
        field("platform", alias($._upper_name, $.name)),
        ".",
        field("operation", $.name),
        "(",
        optional(commaSep1(field("argument", $._value))),
        ")",
      ),

    call_step: ($) =>
      seq(
        field("platform", $._word),
        ".",
        field("operation", $.name),
        "(",
        optional(commaSep1(field("argument", $._value))),
        ")",
      ),

    return_step: ($) => seq("return", field("value", $._value)),

    params: ($) => seq("(", field("left", $.name), ",", field("right", $.name), ")"),

    // opSym = "+" | "-"
    _op_sym: () => choice("+", "-"),

    // What a short op line grants: a symbol, or a list's `first` or `append`.
    // A short op line can grant predicate operators.
    _granted: ($) => choice($._op_sym, "/", "*", "first", "append", alias($._predicate_op, $.comparison)),

    // A comparison uses one or two punctuation tokens.
    _predicate_op: () => choice(seq(choice("=", "!"), "="), seq(choice("<", ">"), optional("="))),

    // value = term { opSym term }   -- read left to right
    _value: ($) => choice($.range_value, $._arith_value),
    _arith_value: ($) => choice($.binary, $._quotient),
    _quotient: ($) => choice(alias($._division, $.binary), $._term),

    range_value: ($) => seq(field("start", $._arith_value), ".", ".", "<", field("end", $._arith_value)),

    binary: ($) =>
      prec.left(seq(field("left", $._arith_value), field("operator", $._op_sym), field("right", $._quotient))),

    _division: ($) =>
      prec.left(2, seq(field("left", $._quotient), field("operator", choice("/", "*")), field("right", $._term))),

    // term = "(" arithmetic ")"   -- one operation: (a + b) / c
    group: ($) => seq("(", choice($.binary, alias($._division, $.binary)), ")"),

    // term = [ "-" ] number
    //      | name "(" field { "," field } ")"   -- a tag with parts
    //      | name { "." name }                   -- a name, a tag, or a part of one
    //      | "(" field { "," field } ")"
    //      | "(" name { "." name } "with" field { "," field } ")"   -- a copy: (m with day = 12)
    //      | text                                  -- text: "hello"
    //      | name "(" [ value { "," value } ] ")"  -- a call: echo(request.body)
    //      | "[" [ value { "," value } ] "]"     -- a list: ["Ada", "Bo"]
    //      | term "." name "(" [ value { "," value } ] ")"  -- a type's function: price.doubled()
    _term: ($) =>
      choice(
        $.number, $.decimal, $.text, $.negative, $.tag_value, $.call, $._word, $.path, $.fields, $.copy_value, $.group, $.list_value,
        $.method_call, $.match_value, $.if_value, $.for_value, $.predicate_lambda, $.removal_value, $.insertion_value, $.lookup_value, $.typed_count,
      ),

    typed_count: ($) =>
      seq("count", "<", field("type", $.name), ">", "(", field("list", $._value), ")"),

    removal_value: ($) =>
      seq(choice($.call, alias($._set_removal_call, $.call)), "{", choice(
        seq(alias($._no_match_arm, $.match_arm), alias($._matched_arm, $.match_arm)),
        seq(alias($._matched_arm, $.match_arm), alias($._no_match_arm, $.match_arm)),
      ), "}"),

    insertion_value: ($) =>
      seq($.call, "{", choice(
        seq(alias($._already_present_arm, $.match_arm), alias($._inserted_arm, $.match_arm)),
        seq(alias($._inserted_arm, $.match_arm), alias($._already_present_arm, $.match_arm)),
      ), "}"),

    lookup_value: ($) =>
      prec.dynamic(1, seq(alias($._map_lookup_call, $.call), "{", choice(
        seq(alias($._no_match_arm, $.match_arm), alias($._matched_arm, $.match_arm)),
        seq(alias($._matched_arm, $.match_arm), alias($._no_match_arm, $.match_arm)),
      ), "}")),

    _map_lookup_call: ($) =>
      seq(alias("getItem", $.name), "(", commaSep1($._value), ")"),

    _already_present_arm: ($) => seq("alreadyPresent", "=", ">", choice($._value, $.match_block)),
    _inserted_arm: ($) =>
      seq("inserted", "(", $.name, ")", "=", ">", choice($._value, $.match_block)),

    _set_removal_call: ($) =>
      seq("removeItem", "<", $.name, ">", "(", commaSep1($._value), ")"),

    _no_match_arm: ($) => seq("noMatch", "=", ">", choice($._value, $.match_block)),
    _matched_arm: ($) =>
      seq("matched", "(", $.name, ")", "=", ">", choice($._value, $.match_block)),

    for_value: ($) =>
      seq(
        "for",
        field("item", $.name),
        "in",
        field("collection", $._value),
        "with",
        field("accumulator", $.name),
        "=",
        field("initial", $._value),
        field("body", $.match_block),
      ),

    predicate_lambda: ($) =>
      seq("fn", "(", field("parameter", $.name), ":", field("type", $.name), ")", "{", $._joined, "}"),

    // Comparisons joined by `and` and `or`; Lean reads `and` as binding tighter.
    // Parentheses hold at least two: (a < b or b < c) and c < d
    _joined: ($) => seq($._compared, repeat(seq(choice("and", "or"), $._compared))),
    _compared: ($) => field("condition", choice($.comparison, $.call, alias($.condition_group, $.group))),
    condition_group: ($) => seq("(", $._compared, repeat1(seq(choice("and", "or"), $._compared)), ")"),

    // term = "if" joined block "else" ( "if" … | block )
    //   -- each branch a block like a match arm's; the final `else` is required
    if_value: ($) =>
      seq(
        "if",
        $._joined,
        field("then", $.match_block),
        "else",
        field("else", choice($.if_value, $.match_block)),
      ),

    // comparison = value ( "==" | "!=" ) value
    comparison: ($) => seq(field("left", $._value), $._predicate_op, field("right", $._value)),

    // A value chosen by the tag of a name, part or direct call.
    match_value: ($) => seq("match", field("subject", choice($._word, $.path, $.call)), "{", repeat($.match_arm), "}"),

    // arm = name "=>" ( value | "{" { step } value "}" )
    match_arm: ($) =>
      seq(field("tag", $._word), "=", ">", field("value", choice($.match_block, $._value))),

    // An arm's block: its steps, then its value. `Upper.word(` starts a platform call,
    // as at the start of a test line; anything else is the block's value.
    match_block: ($) =>
      seq(
        "{",
        repeat(choice($.let_step, $.ask_step, alias($._arm_call_step, $.call_step))),
        field("value", $._lead_value),
        "}",
      ),

    _arm_call_step: ($) =>
      seq(
        field("platform", alias($._upper_name, $.name)),
        ".",
        field("operation", $.name),
        "(",
        optional(commaSep1(field("argument", $._value))),
        ")",
      ),

    // A call of a type's function, on a name, a path or a call, chained.
    method_call: ($) =>
      seq(
        field("target", choice($._word, alias($._path_prefix, $.path), $.call, $.method_call)),
        ".",
        field("name", $.name),
        "(",
        optional(commaSep1(field("argument", $._value))),
        ")",
      ),

    // The same values where a `let` step's value starts: there `Upper.word(` is a
    // platform's operation, so no call of a type's function is on a bare capitalized name.
    _lead_value: ($) => choice(alias($._lead_range, $.range_value), $._lead_arith_value),
    _lead_arith_value: ($) => choice(alias($._lead_binary, $.binary), $._lead_quotient),
    _lead_quotient: ($) => choice(alias($._lead_division, $.binary), $._lead_term),

    _lead_range: ($) => prec.right(seq(field("start", $._lead_arith_value), ".", ".", "<", field("end", $._arith_value))),

    // In an arm's block, `let a: T = x - 1` keeps `- 1`, as Lean reads it, and is not
    // followed by the block's value `-1`.
    _lead_binary: ($) =>
      prec.left(1, seq(field("left", $._lead_arith_value), field("operator", $._op_sym), field("right", $._quotient))),

    _lead_division: ($) =>
      prec.left(2, seq(field("left", $._lead_quotient), field("operator", choice("/", "*")), field("right", $._term))),

    _lead_term: ($) =>
      choice(
        $.number, $.decimal, $.text, $.negative, $.tag_value, $.call, $._word, $.path, $.fields, $.copy_value, $.group, $.list_value,
        alias($._lead_method_call, $.method_call), $.match_value, $.if_value, $.for_value, $.predicate_lambda, $.removal_value, $.insertion_value, $.lookup_value, $.typed_count,
      ),

    _lead_method_call: ($) =>
      seq(
        field("target", choice($.name, alias("count", $.name), alias($._path_prefix, $.path), $.call, alias($._lead_method_call, $.method_call))),
        ".",
        field("name", $.name),
        "(",
        optional(commaSep1(field("argument", $._value))),
        ")",
      ),

    // A word: a name, or one that starts with a capital, where Lean asks which.
    _word: ($) => choice($.name, alias($._upper_name, $.name), alias("count", $.name), alias("getItem", $.name)),

    // A word that starts with an ASCII capital. Only where a capital matters, the
    // start of a `let` step's value and of a test line, is it told from a name.
    _upper_name: () => token(prec(1, /[A-Z][^ \t\r\n:,()|=+*\/\-.{}"<>!\[\]]*/)),

    list_value: ($) => seq("[", optional(commaSep1(field("item", $._value))), "]"),

    // A call is told from a tag with parts as Lean tells them: after `name(`, a
    // word then `=` is a part; anything else is a value.
    // Precedence: in an arm's block, `let a: T = f(x)` is a call, as Lean reads it,
    // and not `f` followed by the block's value `(x)`; so for a tag with parts.
    call: ($) =>
      prec(1, seq(field("function", $._word), "(", optional(commaSep1(field("argument", $._value))), ")")),

    // A negative number: `-` where a term starts, then a number. After a term, `-`
    // is subtraction, so `a - -3` is `a` minus negative 3.
    decimal: ($) => seq(optional("-"), $.number, ".", $.number),
    negative: ($) => seq("-", choice($.number, $._not_a_number)),

    // A word after `-` that is not a number, such as `256type` or `a`, which Lean
    // does not read (P6). Offering the name here makes the lexer read the whole
    // word, as Lean does, instead of `256` then `type`; nothing can follow it, so
    // it never parses.
    _not_a_number: ($) => seq($.name, $.never),

    // A token no text matches. It is named, not hidden, so that tree-sitter
    // reports it as missing instead of passing over it.
    never: () => token(/[^\s\S]/),

    tag_value: ($) => prec(1, seq(field("tag", $._word), field("fields", $.fields))),

    // A path stops before `.name(`, a call of a type's function: read left to right,
    // so that after each part the parser can still take that call.
    path: ($) => $._path_prefix,

    _path_prefix: ($) =>
      choice(seq($._word, ".", field("part", $.name)), seq($._path_prefix, ".", field("part", $.name))),

    fields: ($) => seq("(", commaSep1($.field), ")"),

    copy_value: ($) =>
      seq("(", field("copied", choice($._word, $.path)), "with", commaSep1($.field), ")"),

    // field = name "=" value
    field: ($) => seq(field("name", $._word), "=", field("value", $._value)),

    // A word of ASCII digits and nothing else; a longer word, such as `12a`, is a name.
    number: () => /[0-9]+/,

    parts: ($) => seq("(", commaSep1($.part), ")"),

    // part = name ":" name
    part: ($) => seq(field("name", $.name), ":", field("type", $.name)),

    // Text, "hello": from a quote to the next quote that no `` escapes, on one line.
    // Lean reads only the escapes \" \\ \n and \t (P24), and a quote nothing
    // closes is an error (P25); neither is text here, so neither parses.
    // Its escapes are nodes of their own, for coloring; Lean reads the whole text as
    // one token, so the drift check leaves them out.
    text: ($) =>
      seq(
        '"',
        repeat(choice(token.immediate(prec(1, /[^"\\\n]+/)), $.escape_sequence)),
        token.immediate('"'),
      ),

    escape_sequence: () => token.immediate(/\\["\\nt]/),

    // A word: a run of characters that are not whitespace or punctuation.
    name: () => /[^ \t\r\n:,()|=+*\/\-.{}"<>!\[\]]+/,
  },
});
