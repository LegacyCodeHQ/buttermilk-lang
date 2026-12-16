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

test("offsets count characters, so a name after é starts where VS Code puts it", () => {
  const [, name] = tokens("type Célsius: u8");
  assert.deepEqual([name.offset, name.length], [5, 7]);
});

test("a file it cannot read still gets the tokens it can", () => {
  assert.ok(shown("type A: u8\ntype").includes("A type declaration"));
});
