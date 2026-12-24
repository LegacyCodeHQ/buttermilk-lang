; What each piece of a Buttermilk file is, for coloring. The names follow
; tree-sitter's common capture names, so editors color them without setup.

["type" "let" "op" "fn" "needs" "return" "entry" "platform" "in" "out" "test" "returns" "import" "requires" "ensures" "match" "if" "else" "for" "with" "when" "and" "or" "promises" "assumes" "unwraps"] @keyword
(unwraps type: (name) @type)
(precondition subject: (name) @variable.parameter.reference)
((postcondition subject: (name) @keyword) (#eq? @keyword "result"))
(postcondition bound: (name) @variable.parameter.reference)
(postcondition addend: (name) @variable.parameter.reference)
(postcondition result_field: (name) @property)
(postcondition input_field: (name) @property)
(precondition input_field: (name) @property)
(precondition addend: (name) @variable.parameter.reference)
(precondition parameter: (name) @variable.parameter.reference)
(precondition parameter_field: (name) @property)
(precondition bound: (name) @constructor)
(precondition [">" "<" "=" "!" "==" "!="] @operator)
(postcondition [">" "<" "=" "!"] @operator)

; Types: the one declared, what it is stored as, a part's type, a value's type.
(type_decl name: (name) @type.definition)
(platform_decl name: (name) @type.definition)
(platform_type name: (name) @type.definition)
(type_decl body: (name) @type)
(platform_type body: (name) @type)
(part type: (name) @type)
(value_decl type: (name) @type)
(op_decl type: (name) @type)
(list_type "list" @type)
(list_type item: (name) @type)
(range_type "range" @type)
(range_type item: (name) @type)
(op_decl ["first" "count" "append"] @function.method)
(fn_decl result: (name) @type)
(let_step type: (name) @type)
(ask_step type: (name) @type)

; Platforms, their operations and parameters.
(op_sig name: (name) @function.method)
(op_sig result: (name) @type)
(param name: (name) @variable.parameter)
(param type: (name) @type)

; Functions, the platforms they need, and the operations they call.
(fn_decl name: (name) @function)
; A conversion, `Minute(…)`: a type's name where a call's function goes.
((call function: (name) @type) (#match? @type "^[A-Z]"))
(call function: (name) @function)
(method_call name: (name) @function.method)
(run_step function: (name) @function)
(needs (name) @type)
(call_step platform: (name) @type)
(ask_step platform: (name) @type)
(ask_step operation: (name) @function.method)
(answer_step platform: (name) @type)
(answer_step operation: (name) @function.method)
(call_step operation: (name) @function.method)

; Choices and the tags that pick one.
(choice tag: (name) @constructor)
(tag_value tag: (name) @constructor)
(match_arm tag: (name) @constructor)
(match_arm ["|" "=" ">"] @operator)
(comparison ["=" "!" "<" ">"] @operator)
(range_value ["." "<"] @operator)
(limits ["." "<"] @operator)

; Parts of types and of values.
(part name: (name) @property)
(field name: (name) @property)
(path part: (name) @property)

(for_value item: (name) @variable)
(for_value accumulator: (name) @variable)
(postcondition item: (name) @variable)
(value_decl name: (name) @variable)
(let_step name: (name) @variable)
(ask_step name: (name) @variable)

(params (name) @variable.parameter)

(decimal) @number
(negative) @number
(number) @number
(text) @string
(escape_sequence) @string.escape

["+" "-" "/" "*"] @operator

[":" "," "|" "."] @punctuation.delimiter
(let_step "=" @punctuation.delimiter)
(value_decl "=" @punctuation.delimiter)
(field "=" @punctuation.delimiter)
(op_decl "=" @punctuation.delimiter)
["(" ")" "{" "}" "[" "]"] @punctuation.bracket
(list_type ["<" ">"] @punctuation.bracket)
(range_type ["<" ">"] @punctuation.bracket)

; Imports: the file a name comes from.
(import_decl path: (name) @module)
