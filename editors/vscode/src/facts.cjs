// The verifier's view of the cursor, as Lean's infoview shows a proof's state: the
// ranges known after the cursor's line, and each check on that line with its outcome.
// The server decides all of it (`buttermilk/facts`); this only lays it out.

const escape = (s) =>
  String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c]);

/** Inline code from the server's backticks: `x > 0`. */
const code = (s) => escape(s).replace(/`([^`]*)`/g, "<code>$1</code>");

/** The panel's body for a `buttermilk/facts` result: null when the file does not
 * type-check or the cursor is outside a function or test. */
function render(result) {
  if (!result) {
    return `<p class="none">Nothing known here: put the cursor in a function or a test of a file that type-checks.</p>`;
  }
  const facts = result.facts.length
    ? `<table>${result.facts
        .map((f) => `<tr><td><code>${escape(f.name)}</code></td><td>${escape(f.range)}</td></tr>`)
        .join("")}</table>`
    : `<p class="none">No ranges known.</p>`;
  const checks = result.checks.length
    ? `<h2>Checks on this line</h2><ul>${result.checks
        .map(
          (c) =>
            `<li class="${c.proved ? "proved" : "failed"}">${c.proved ? "✓" : "✗"} ${code(c.check)}<br><span>${code(c.detail)}</span></li>`,
        )
        .join("")}</ul>`
    : "";
  return `<h2>Known before line ${result.line + 1}</h2>${facts}${checks}`;
}

/** The whole page, styled with the editor's colors. */
function page(body) {
  return `<!DOCTYPE html><html><head><meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline';">
<style>
body { font-family: var(--vscode-font-family); font-size: var(--vscode-font-size); color: var(--vscode-foreground); }
h2 { font-size: 1em; font-weight: 600; margin: 1em 0 .4em; }
code { font-family: var(--vscode-editor-font-family); }
td { padding: .1em 1.2em .1em 0; }
ul { list-style: none; padding: 0; }
li { margin-bottom: .5em; }
li span { color: var(--vscode-descriptionForeground); }
.proved { color: var(--vscode-testing-iconPassed); }
.failed { color: var(--vscode-errorForeground); }
.none { color: var(--vscode-descriptionForeground); }
</style></head><body>${body}</body></html>`;
}

module.exports = { render, page };
