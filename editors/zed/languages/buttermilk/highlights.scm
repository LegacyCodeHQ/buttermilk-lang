; What each piece of a Buttermilk file is, for coloring. The names follow
; tree-sitter's common capture names, so editors color them without setup.

["type" "let" "op" "fn" "needs" "return" "contract" "entry" "platform" "in" "out" "test"] @keyword

; Types: the one declared, what it is stored as, a part's type, a value's type.
(type_decl name: (name) @type.definition)
(platform_decl name: (name) @type.definition)
(type_decl body: (name) @type)
(platform_decl body: (name) @type)
(part type: (name) @type)
(value_decl type: (name) @type)
(op_decl type: (name) @type)
(fn_decl result: (name) @type)
(let_step type: (name) @type)

; Contracts, their operations and parameters.
(contract_decl name: (name) @type.definition)
(op_sig name: (name) @function.method)
(op_sig result: (name) @type)
(param name: (name) @variable.parameter)
(param type: (name) @type)

; Functions, the contracts they need, and the operations they call.
(fn_decl name: (name) @function)
(call function: (name) @function)
(run_step function: (name) @function)
(needs (name) @type)
(call_step contract: (name) @type)
(call_step operation: (name) @function.method)

; Choices and the tags that pick one.
(choice tag: (name) @constructor)
(tag_value tag: (name) @constructor)

; Parts of types and of values.
(part name: (name) @property)
(field name: (name) @property)
(path part: (name) @property)

(value_decl name: (name) @variable)
(let_step name: (name) @variable)

(params (name) @variable.parameter)

(negative) @number
(number) @number
(text) @string
(escape_sequence) @string.escape

["+" "-"] @operator

[":" "," "=" "|" "."] @punctuation.delimiter
["(" ")" "{" "}"] @punctuation.bracket
