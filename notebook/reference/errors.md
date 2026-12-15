# Errors

**Status:** Proposed

Buttermilk is written by agents first and people second. Every error is written
for both: an agent can act on it without reading anything else, and a person can
read it at a glance.

## What an error holds

Each error is typed data with four parts:

| Part     | Holds                                   | Example                |
| -------- | --------------------------------------- | ---------------------- |
| ID       | A stable identifier, never reused       | `P3`                   |
| Position | The line and column, counted from 1     | `1:14`                 |
| Found    | What is at that position                | `` `u8` ``, end of file |
| Fix      | What to write instead                   | `type Celsius: u8`     |

The ID is the error's name: its message may be reworded, but its ID never
changes. Each ID links to the rule it comes from in this notebook.

## How an error is printed

As text:

```
error[P3]: expected `:` after the type's name
  at 1:14
  found: `u8`
  write: type Celsius: u8
```

Text is the only format for now. Because each error is typed data, another
format, such as JSON, is a new way of printing it, not a change to the errors.

## IDs

| Prefix | Errors from      | Rules                              |
| ------ | ---------------- | ---------------------------------- |
| `P`    | Reading the text | [Reading errors](#reading-errors)  |
| `T`    | Types            | [Types](./types#rules)             |

### Reading errors

| ID  | Error                                    | Write                |
| --- | ---------------------------------------- | -------------------- |
| P1  | Expected `type`                          | `type Celsius: u8`   |
| P2  | Expected the type's name after `type`    | `type Celsius: u8`   |
| P3  | Expected `:` after the type's name       | `type Celsius: u8`   |
| P4  | Expected the representation after `:`    | `type Celsius: u8`   |
