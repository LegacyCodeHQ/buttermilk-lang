# Strings

**Status:** Decided

`string` is text: an immutable sequence of Unicode characters, as in Rust,
Kotlin and TypeScript. Like `int`, it is a primitive, used only through a
declared type (T2):

```bm unread
type Body: string
let greeting: Body = "hello"
```

## Literals

| Written | Is |
| ------- | -- |
| `"hello"` | Text, in double quotes |
| `\"` | A quote |
| `\\` | A backslash |
| `\n` | A line break |
| `\t` | A tab |

- Any Unicode character may appear inside.
- A literal stays on one line; a line break in it is written `\n`.
- Any other character after `\` is an error (P24), as in Rust and Go, rather than
  kept as it is: `"c:\q"` is refused.
- A literal with no closing quote on its line is an error (P25).

A text literal fits only a type stored as `string`, and a number only a type
stored as `int` (V5). A literal takes the type of the place it is written.

## What a string does

Nothing yet: it is written, and passed around, in values, parts, arguments and
results. There is no joining, length or comparison; `op Body: +` is refused (O2).
Turning other values into text is not part of the language: every type would need
a way to become text, written or given for free.

## Not decided yet

- Operations on strings, when a real case needs one.
