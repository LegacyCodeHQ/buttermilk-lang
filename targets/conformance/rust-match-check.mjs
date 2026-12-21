import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { referenceMatches } from "./match-reference.mjs";

// The checked Rust declarations are a subset of the language. Tokenize
// enclosing source too, so a comment, literal, or nested item cannot
// masquerade as the generated function. Cargo checks the full program.
function rustTokens(source) {
  const skip = /\s+|\/\/[^\r\n]*/y;
  const atom = /(?:br|cr|r)(#*)"[\s\S]*?"\1|(?:b|c)?"(?:\\[\s\S]|[^"\\])*"|b?'(?:\\.|[^'\\\r\n])'|(?:r#)?[A-Za-z_][A-Za-z_0-9]*|[0-9][A-Za-z_0-9]*|<<=|>>=|::|=>|->|<=|>=|==|!=|&&|\|\||<<|>>|\.\.=|\.\.\.|[+\-*/%&|^]=|\.\.|[^\s]/y;
  const tokens = [];
  for (let i = 0; i < source.length;) {
    skip.lastIndex = i;
    if (skip.exec(source)) {
      i = skip.lastIndex;
    } else if (source.startsWith("/*", i)) {
      let depth = 1;
      i += 2;
      while (i < source.length && depth !== 0) {
        if (source.startsWith("/*", i)) { depth++; i += 2; }
        else if (source.startsWith("*/", i)) { depth--; i += 2; }
        else i++;
      }
      assert.equal(depth, 0, "unclosed Rust comment");
    } else {
      atom.lastIndex = i;
      const token = atom.exec(source);
      assert.ok(token, `invalid Rust token at ${i}`);
      tokens.push(token[0]);
      i = atom.lastIndex;
    }
  }
  return tokens;
}

function functionTokens(tokens, name, receiver) {
  let depth = 0;
  let inReceiver = false;
  let body;
  for (let i = 0; i < tokens.length; i++) {
    const token = tokens[i];
    if (receiver && depth === 0 && token === "impl" && tokens[i + 1] === receiver && tokens[i + 2] === "{") {
      inReceiver = true;
      depth++;
      i += 2;
      continue;
    }
    const inScope = receiver ? inReceiver && depth === 1 : depth === 0;
    if (inScope && token === "pub" && tokens[i + 1] === "fn" && tokens[i + 2] === name) {
      assert.ok(!body, `duplicate Rust function ${name}`);
      const open = tokens.indexOf("{", i + 3);
      assert.ok(open !== -1, `missing body for ${name}`);
      let braces = 1;
      let close = open + 1;
      for (; close < tokens.length; close++) {
        if (tokens[close] === "{") braces++;
        if (tokens[close] === "}" && --braces === 0) break;
      }
      assert.equal(braces, 0, `unclosed body for ${name}`);
      body = tokens.slice(i, close + 1);
      i = close;
    } else if (token === "{" || token === "(" || token === "[") {
      depth++;
    } else if (token === "}" || token === ")" || token === "]") {
      depth--;
      if (depth === 0) inReceiver = false;
    }
  }
  assert.ok(body, `missing Rust function ${name}`);
  return body;
}

export function checkRustMatches(program, readGenerated, required = []) {
  const matches = referenceMatches("rust", program, required);
  const files = new Map();
  for (const ref of matches) {
    if (!files.has(ref.file)) files.set(ref.file, rustTokens(readGenerated(ref.file)));
    const got = functionTokens(files.get(ref.file), ref.name, ref.receiver);
    const expected = rustTokens(ref.source);
    let i = 0;
    while (i < expected.length && got[i] === expected[i]) i++;
    if (i !== expected.length || i !== got.length) {
      throw new Error(`${ref.file}:${ref.name}: token ${i + 1} differs from IR; expected ${expected[i]}, got ${got[i]}`);
    }
  }
  return matches.length;
}

if (import.meta.main) {
  const [path, directory, ...required] = process.argv.slice(2);
  try {
    const program = JSON.parse(readFileSync(path, "utf8"));
    const count = checkRustMatches(program, (file) => readFileSync(join(directory, file), "utf8"), required);
    if (count) console.log(`checked ${count} emitted Rust declarations against IR`);
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
