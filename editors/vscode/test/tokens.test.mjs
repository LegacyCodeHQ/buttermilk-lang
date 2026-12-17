// The extension's tokens for a file, from the grammar and its queries.

import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { test } from "node:test";

const { load } = createRequire(import.meta.url)("../src/tokens.cjs");
const { tokens } = await load();

/** Each token as its text and what it is. */
const shown = (text) =>
  tokens(text).map((t) => [text.slice(t.offset, t.offset + t.length), t.type, ...t.modifiers].join(" "));

test("a type, its choices and their parts", () => {
  assert.deepEqual(shown("type Shape: circle(radius: Meters) | dot"), [
    "type keyword",
    "Shape type declaration",
    "circle enumMember",
    "radius property",
    "Meters type",
    "dot enumMember",
  ]);
});

test("a value and an operation", () => {
  assert.deepEqual(shown("let a: Meters = 3\nop Point: + (p, q) = (x = p.x + q.x)"), [
    "let keyword",
    "a variable declaration",
    "Meters type",
    "3 number",
    "op keyword",
    "Point type",
    "+ operator",
    "p parameter declaration",
    "q parameter declaration",
    "x property",
    "x property",
    "+ operator",
    "x property",
  ]);
});

test("main, the platforms it needs, and its steps", () => {
  assert.deepEqual(
    shown("entry fn main(): ExitCode needs { Console } {\n  let t: Meters = 1\n  Console.print(t)\n  return 0\n}"),
    [
      "entry keyword",
      "fn keyword",
      "main function declaration",
      "ExitCode type",
      "needs keyword",
      "Console type",
      "let keyword",
      "t variable declaration",
      "Meters type",
      "1 number",
      "Console type",
      "print method",
      "return keyword",
      "0 number",
    ],
  );
});

test("a negative number is one number, not a minus and a number", () => {
  assert.deepEqual(shown("let a: M = b - -3"), [
    "let keyword",
    "a variable declaration",
    "M type",
    "- operator",
    "-3 number",
  ]);
});

test("offsets count characters, so a name after é starts where VS Code puts it", () => {
  const [, name] = tokens("type Célsius: u8");
  assert.deepEqual([name.offset, name.length], [5, 7]);
});

test("a file it cannot read still gets the tokens it can", () => {
  assert.ok(shown("type A: u8\ntype").includes("A type declaration"));
});

test("a list type: list and its item are types", () => {
  assert.deepEqual(shown("type Names: list<Name>+"), [
    "type keyword",
    "Names type declaration",
    "list type",
    "Name type",
    "+ operator",
  ]);
});

test("an import: its path and the names it brings", () => {
  assert.deepEqual(shown("import std.lists { Count }"), [
    "import keyword",
    "std namespace",
    "lists namespace",
  ]);
});

test("verification keywords and operators stay inside the signature", () => {
  const parts = shown("fn f(x: N): N requires x > 0 ensures result >= -1 { return x }");
  assert.deepEqual(parts.slice(parts.indexOf("requires keyword"), -1), [
    "requires keyword", "x parameter", "> operator", "0 number",
    "ensures keyword", "result keyword", "> operator", "= operator", "-1 number",
  ]);
});
