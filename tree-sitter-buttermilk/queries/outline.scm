; The outline of a Buttermilk file, for an editor's symbol list: each declaration,
; and inside a type its parts and choices, inside a contract its operations.
; @item is the whole entry, @name what it is listed as, @context the words
; around the name that tell what kind of declaration it is.

(type_decl "type" @context name: (name) @name) @item
(platform_decl "platform" @context "type" @context name: (name) @name) @item
(choice tag: (name) @name) @item
(part name: (name) @name) @item

(value_decl "let" @context name: (name) @name) @item

(op_decl "op" @context type: (name) @name) @item

(fn_decl "entry"? @context "fn" @context name: (name) @name) @item

(contract_decl "contract" @context name: (name) @name) @item
(op_sig "fn" @context name: (name) @name) @item

(test_decl "test" @context name: (name) @name) @item
