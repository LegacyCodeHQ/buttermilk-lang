import { existsSync, readFileSync } from "node:fs";
import { resolve } from "node:path";
import { Language, Parser, Query } from "web-tree-sitter";

// Color Buttermilk examples with the tree-sitter grammar, the one editors use, so
// the notebook shows code as an editor does:
//
//   ```bm
//   type Meters: u8
//   ```
//
// Shiki still renders the block, so it looks and behaves like every other one; its
// tokens are replaced with ones from the grammar's highlighting queries, colored
// by the same themes. An example the grammar does not read yet is drift: the
// build warns, and colors it as far as the grammar reads it. Whether Lean reads
// every example is checked by make check (tree-sitter-buttermilk/conform.mjs). An
// example of syntax the Lean reader does not read yet is marked, and not warned
// about:
//
//   ```bm unread
//   op Meters: +, -
//   ```

/** The language name examples are marked with, and the mark for unread ones. */
export const lang = "bm";
const unread = "unread";

/** Shiki's language for `bm`: no rules of its own, as the grammar colors it. */
export const shikiLanguage = { name: lang, scopeName: "source.buttermilk", patterns: [] };

// The TextMate scope each highlighting capture is colored as, in the theme.
const scopes: Record<string, string> = {
  keyword: "keyword",
  "type.definition": "entity.name.type",
  type: "entity.name.type",
  constructor: "variable.other.enummember",
  property: "variable.other.property",
  variable: "variable",
  "variable.parameter": "variable.parameter",
  "variable.parameter.reference": "variable.parameter",
  operator: "keyword.operator",
  function: "entity.name.function",
  "function.method": "entity.name.function",
  number: "constant.numeric",
};

type Rule = { scope?: string | string[]; settings: { foreground?: string } };
type Theme = { fg: string; settings: Rule[] };
type Token = { content: string; offset: number; htmlStyle: Record<string, string> };
type Highlighter = { getTheme(name: string): Theme };

/** Whether two styles color text alike. */
const same = (a: Record<string, string>, b: Record<string, string>) =>
  Object.keys(a).length === Object.keys(b).length && Object.keys(a).every((k) => a[k] === b[k]);

/** A theme's foreground for a scope: its most specific rule that names the scope
 * or a scope it is part of, as TextMate themes are read. */
function foreground(theme: Theme, scope: string): string {
  let best = { length: -1, color: theme.fg };
  for (const rule of theme.settings) {
    const color = rule.settings.foreground;
    if (!color || !rule.scope) continue;
    const selectors = Array.isArray(rule.scope) ? rule.scope : rule.scope.split(",");
    for (const selector of selectors.map((s) => s.trim())) {
      const matches = scope === selector || scope.startsWith(`${selector}.`);
      if (matches && selector.length > best.length) best = { length: selector.length, color };
    }
  }
  return best.color;
}

/** The grammar, its highlighting queries, and a Shiki transformer that colors
 * `bm` blocks with them. `root` is the repository root. */
export async function buttermilkHighlight(root: string) {
  const wasm = resolve(root, "tree-sitter-buttermilk/tree-sitter-buttermilk.wasm");
  if (!existsSync(wasm)) {
    throw new Error(`${wasm} is missing: build it with \`npm run tree-sitter:wasm\` from the repository root`);
  }
  await Parser.init();
  const language = await Language.load(wasm);
  const parser = new Parser();
  parser.setLanguage(language);
  const query = new Query(
    language,
    readFileSync(resolve(root, "tree-sitter-buttermilk/queries/highlights.scm"), "utf8"),
  );

  // Each theme's color for each capture, and for text no capture names.
  let themes: { light: Theme; dark: Theme } | undefined;
  const style = (capture: string | undefined): Record<string, string> => {
    if (!themes) throw new Error("buttermilkHighlight: shikiSetup was not run");
    const scope = capture === undefined ? undefined : scopes[capture];
    return {
      "--shiki-light": scope ? foreground(themes.light, scope) : themes.light.fg,
      "--shiki-dark": scope ? foreground(themes.dark, scope) : themes.dark.fg,
    };
  };

  /** Tokens for the source, a line at a time, each run of text of one color. */
  function tokens(source: string, attrs: string): Token[][] {
    const tree = parser.parse(source);
    if (!tree) throw new Error("tree-sitter could not parse a bm example");
    if (tree.rootNode.hasError && !attrs.split(/\s+/).includes(unread)) {
      console.warn(
        `drift: the tree-sitter grammar does not read this bm example yet, so it is colored only in part:\n${source}`,
      );
    }
    // What each character is; where captures overlap, the first query pattern wins.
    const capture: (string | undefined)[] = new Array(source.length);
    for (const { name, node } of query.captures(tree.rootNode)) {
      for (let i = node.startIndex; i < node.endIndex; i++) capture[i] ??= name;
    }
    tree.delete();

    const lines: Token[][] = [];
    let offset = 0;
    for (const line of source.split("\n")) {
      const runs: Token[] = [];
      for (let i = 0; i < line.length; i++) {
        const at = offset + i;
        const last = runs.at(-1);
        const htmlStyle = style(capture[at]);
        if (last && same(last.htmlStyle, htmlStyle)) last.content += line[i];
        else runs.push({ content: line[i] ?? "", offset: at, htmlStyle });
      }
      lines.push(runs);
      offset += line.length + 1;
    }
    return lines;
  }

  return {
    /** For VitePress's `markdown.shikiSetup`: read the themes' colors. */
    shikiSetup(highlighter: Highlighter) {
      themes = { light: highlighter.getTheme("github-light"), dark: highlighter.getTheme("github-dark") };
    },
    /** For VitePress's `markdown.codeTransformers`. */
    transformer: {
      name: "buttermilk:tree-sitter",
      tokens(this: { options: { lang: string; meta?: { __raw?: string } }; source: string }) {
        if (this.options.lang !== lang) return;
        return tokens(this.source, this.options.meta?.__raw ?? "");
      },
    },
  };
}
