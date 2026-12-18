// The facts panel lays out what `buttermilk/facts` answers, and decides nothing.

import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { test } from "node:test";

const { render, page } = createRequire(import.meta.url)("../src/facts.cjs");

test("the ranges known before a line, then the checks on it", () => {
  const html = render({
    line: 6,
    facts: [{ name: "x", range: "at least 1" }],
    checks: [
      { check: "`removeOne` requires `x > 0`", proved: true, detail: "the argument is 5" },
      { check: "`removeOne` requires `x > 0`", proved: false, detail: "the known lower bound is 0, need at least 1" },
    ],
  });
  assert.match(html, /<h2>Known before line 7<\/h2>/);
  assert.match(html, /<td><code>x<\/code><\/td><td>at least 1<\/td>/);
  assert.match(html, /<li class="proved">✓ <code>removeOne<\/code> requires <code>x &gt; 0<\/code><br><span>the argument is 5<\/span>/);
  assert.match(html, /<li class="failed">✗ /);
});

test("no answer, and no ranges, say so", () => {
  assert.match(render(null), /Nothing known here/);
  assert.match(render({ line: 0, facts: [], checks: [] }), /No ranges known/);
});

test("the server's text is escaped, and the page runs no script", () => {
  assert.doesNotMatch(render({ line: 0, facts: [{ name: "<b>", range: "1" }], checks: [] }), /<b>/);
  assert.match(page(""), /default-src 'none'/);
});
