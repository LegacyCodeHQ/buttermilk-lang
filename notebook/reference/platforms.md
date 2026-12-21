# Platforms

**Status:** Decided

## The problem

What the world outside Buttermilk provides was declared two ways: a contract with
a keyword of its own, `contract Console { … }`, and a platform type with a
modifier, `platform in type Request: …`. Both describe the same boundary, behaviour
the platform provides and data it provides, yet nothing in `contract` said
"platform".

## A platform

A `platform` declares what one platform provides, in one place: the data that
comes and goes, and the operations Buttermilk calls.

```bm
platform Console {
  fn print(value: any): unit
}

platform Http {
  in type Request: (body: Body)

  out type Response: (status: Status, body: Body)
}

platform Store {
  out type Record: (id: Id, body: Body)

  fn save(record: Record): unit
}
```

- **What it holds:** types, each `in`, `out` or `in out`
  ([Platform types](./platform-types)), and operations, each a `fn` the agent
  implements ([Contracts](./contracts)), in any order. It may hold only types, as
  a web server that calls Buttermilk does; only operations, as a console
  Buttermilk calls; or both. It holds no logic.
- **Names:** its types are named on their own, `Request`, not `Http.Request`; an
  entry point needs a platform by its name, `needs { Console }`.
- `contract` is no longer a keyword: a contract is a platform's operations.

## Rules

| ID | Rule |
| -- | ---- |
| C1 | A platform's name is no type's, no built-in's and no other platform's |
| C6 | A platform declares something: a type or an operation |
| C7 | A promise reads only its operation's parameters, its platform's queries, numbers, text and choices of what a side is compared with, and compares values of one type ([Promises and assumptions](./promises)) |
| C8 | A promise reads one of its platform's queries: otherwise nothing could check it |
| C9 | An assumption says something |
| U8 | A platform with operations is needed by an entry point |

Its types follow [Platform types](./platform-types)' rules, including B2, and its
operations [Contracts](./contracts)' rules, C2 to C5.

Only a platform with operations is something to call: an entry point needs it,
and a target writes an interface for it, and a placeholder the agent implements.
A platform with only types is never needed: `needs { Http }` is M4, whose fix
says to remove it. The agent's work for it is converting its types, in the entry
point's file in `agent/`.

## In the IR

The IR is as before: each platform type is a type with its direction, and each
platform with operations a contract.
