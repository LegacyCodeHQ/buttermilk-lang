# Start here

Buttermilk is a systems programming language in which nothing passes through a
program without a name and a reason. This notebook records how it is designed:
the ideas each part of the language rests on, what was decided and why, and how
a Lean specification checks that the rules hold.

It is a reference, organized by concept. Each page says what is true now; a
decision that changes is updated in place.

## Why it exists

Some design choices hurt a codebase in the long run, and Buttermilk aims to make
them impossible rather than discouraged:

- **Primitive obsession:** a bare `int` never stands for a meaning; every value has
  a named type.
- **Cyclic dependencies:** nothing may depend on itself.
- **Large classes and types:** data and behaviour stay apart, and types stay
  small.
- **Mixing side effects with logic:** effects are declared, and happen only at the
  edges.

It is a domain modelling language as much as a programming language: a program
reads as a model of its domain.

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
