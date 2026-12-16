; What each piece of a Buttermilk file is, for coloring. The names follow
; tree-sitter's common capture names, so editors color them without setup.

["type" "let"] @keyword

; Types: the one declared, what it is stored as, a part's type, a value's type.
(type_decl name: (name) @type.definition)
(type_decl body: (name) @type)
(part type: (name) @type)
(value_decl type: (name) @type)

; Choices and the tags that pick one.
(choice tag: (name) @constructor)
(tag_value tag: (name) @constructor)

; Parts of types and of values.
(part name: (name) @property)
(field name: (name) @property)

(value_decl name: (name) @variable)

(number) @number

[":" "," "=" "|"] @punctuation.delimiter
["(" ")"] @punctuation.bracket
