# Start here

Buttermilk is a systems programming language in which nothing passes through a
program without a name and a reason. This notebook records how it is designed:
the ideas each part of the language rests on, what was decided and why, and how
a Lean specification checks that the rules hold.

It is a reference, organized by concept. Each page says what is true now; a
decision that changes is updated in place.

## Why it exists

Buttermilk is designed for people and agents working on the same codebase.
Both need to read the domain decisions and use the compiler's feedback. The
language makes those decisions explicit so they can be understood and checked
as the program changes.

- **Give domain values their own types and operations.** Age and weight can
  both use integers as their representation. That gives them no reason to
  support addition with each other. The domain names its types and declares the
  operations it needs. A platform can still represent its exit code as an
  integer.
- **Make the dependency direction visible.** Cyclic dependencies make it hard
  to follow where data and control go. Small types describe data, and separate
  functions describe behaviour.
- **Keep effects at the edges.** Entry points declare the platform contracts
  they need. The language enforces the boundary so the core can be checked
  and tested independently of a framework or service.
- **Reject unused declarations.** An unused declaration is a checker error.
  Removing it can expose another declaration that now has no consumer. This
  keeps unused domain code from accumulating.
- **Record domain decisions in the code.** Buttermilk source has no comments.
  People and agents express meaning through names, types, operations and
  contracts, where the rules that matter to the program can be checked.

The compiler generates the domain code deterministically. An agent can use the
target language's compiler and tools to implement the platform contracts and
wire the generated code into the application's chosen libraries and framework.
That concentrates review of agent-generated code at the boundary. Target
conformance tests exercise the generated code against the Lean reference.
[Function verification](./reference/verification) checks what supported
contracts state. Integration and end-to-end tests still check the assembled
application and its effects.

## Paradigm

Buttermilk keeps data and behaviour apart, as Rust, Elm, Roc and Blood do. A type
declares only what its values are made of; functions, declared outside it, work
on those values. There are no classes and no inheritance.

## How a page reads

- **Concepts** pages each explain one idea the language rests on and the
  programming idea it matches.
- **Language reference** pages each say how one part of the language is written
  and every rule the checker applies to it, each with an ID, a reason, and what
  to write instead.
- Buttermilk examples are marked `bm`, and colored by the
  [tree-sitter grammar](./reference/tree-sitter), as an editor colors them. The
  `make check` fails if Lean does not read an example, so an example is always
  Buttermilk that the language reads. An example of syntax that is
  decided but not yet specified in Lean is marked `bm unread`, and is not checked.
- Each page states every claim in plain words first. Where a claim is specified
  in Lean, the relevant definitions and proofs follow for readers who want to
  see how; every argument can be followed without them.

## Status

Each page starts with a line such as `**Status:** Proposed`.

| Status   | Means                                                             |
| -------- | ----------------------------------------------------------------- |
| Proposed | Written down for discussion, not decided                          |
| Decided  | Settled, with specification and checks appropriate to the subject |
| Deferred | An open question, with when it is decided                         |

Language semantics are specified and checked in Lean. Written syntax and the
wording of problems are specified in this notebook and checked by tests. A
Decided page does not claim that those are proved.
