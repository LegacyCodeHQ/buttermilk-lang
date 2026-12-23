import { existsSync, readFileSync, utimesSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { defineConfig } from "vitepress";
import { buttermilkHighlight, shikiLanguage } from "./buttermilk-highlight.js";
import { leanSnippets } from "./lean-snippets.js";

const root = fileURLToPath(new URL("../..", import.meta.url));
const notebook = fileURLToPath(new URL("..", import.meta.url));
const config = fileURLToPath(import.meta.url);
const buttermilk = await buttermilkHighlight(root);

// Whether a page's status is Proposed.
function isProposed(file: string): boolean {
  return existsSync(file) && /^\*\*Status:\*\* Proposed/m.test(readFileSync(file, "utf8"));
}

// Each sidebar page and whether it was Proposed when the sidebar was built.
const statuses = new Map<string, boolean>();

// A sidebar entry for a page; a page whose status is Proposed is marked, so
// what is still under discussion stands apart from what is decided.
// Use it for every Concepts and Language reference page added to the sidebar.
function page(text: string, link: string) {
  const file = resolve(notebook, `.${link.endsWith("/") ? `${link}index` : link}.md`);
  const proposed = isProposed(file);
  statuses.set(file, proposed);
  return {
    text: proposed
      ? `${text} <span class="proposed" title="Proposed, not decided yet" style="margin-left: 6px; padding: 0 6px; border-radius: 8px; font-size: 11px; line-height: 18px; display: inline-block; color: var(--vp-c-warning-1); background: var(--vp-c-warning-soft);">Proposed</span>`
      : text,
    link,
  };
}

// The Buttermilk design notebook. Math is written as LaTeX between $ signs and
// rendered when the site is built; Lean is included from marked regions of its
// source files, so the notebook shows the code as it is.
export default defineConfig({
  title: "Buttermilk Design Notebook",
  description: "The theory, decisions and specification behind the Buttermilk language.",
  base: process.env.NOTEBOOK_BASE ?? "/",
  cleanUrls: true,
  ignoreDeadLinks: false,
  markdown: {
    math: true,
    config: (md) => leanSnippets(md, root),
    languages: [shikiLanguage],
    shikiSetup: (highlighter) => buttermilk.shikiSetup(highlighter),
    codeTransformers: [buttermilk.transformer],
  },
  vite: {
    // `make check` builds the notebook into dist while a dev server may be
    // running; watching it would reload every page on each build.
    server: { watch: { ignored: ["**/.vitepress/dist/**"] } },
    plugins: [
      {
        // The sidebar is built with the config, so a page changing status
        // reloads the config, as editing it would.
        name: "sidebar-status",
        configureServer(server) {
          server.watcher.on("change", (file) => {
            const before = statuses.get(file);
            if (before === undefined || isProposed(file) === before) return;
            const now = new Date();
            utimesSync(config, now, now);
          });
        },
      },
    ],
  },
  themeConfig: {
    sidebar: [
      { text: "Start here", link: "/" },
      {
        text: "Concepts",
        items: [
          page("Primitives and representations", "/concepts/primitives-and-representations"),
          page("Hoare triples", "/concepts/hoare-triples"),
          page("Transition systems", "/concepts/transition-systems"),
        ],
      },
      {
        text: "Language reference",
        items: [
          page("Types", "/reference/types"),
          page("Values", "/reference/values"),
          page("Operations", "/reference/operations"),
          page("Conversions", "/reference/conversions"),
          page("Dependencies and effects", "/reference/effects"),
          page("Contracts", "/reference/contracts"),
          page("Functions", "/reference/functions"),
          page("Match", "/reference/match"),
          page("Verification", "/reference/verification"),
          page("Lists", "/reference/lists"),
          page("Ranges", "/reference/ranges"),
          page("Iteration", "/reference/for"),
          page("Imports and the standard library", "/reference/imports"),
          page("Platforms", "/reference/platforms"),
          page("Platform types", "/reference/platform-types"),
          page("Promises and assumptions", "/reference/promises"),
          page("Tests", "/reference/tests"),
          page("Files", "/reference/files"),
          page("Errors", "/reference/errors"),
          page("Formatting", "/reference/formatting"),
          page("Tree-sitter grammar", "/reference/tree-sitter"),
          page("Editors", "/reference/editors"),
          page("Editor plugins", "/reference/plugins"),
        ],
      },
      {
        text: "Targets",
        items: [page("Overview", "/targets/"), page("IR", "/targets/ir"), page("TypeScript", "/targets/typescript"), page("Go", "/targets/go"), page("Java", "/targets/java"), page("Rust", "/targets/rust"), page("Swift", "/targets/swift"), page("Dart", "/targets/dart")],
      },
      {
        text: "Primitives",
        items: [
          page("Integers", "/primitives/integers"),
          page("Strings", "/primitives/strings"),
          page("Unsigned integers", "/primitives/unsigned-integers"),
          page("Signed integers", "/primitives/signed-integers"),
          page("Floating-point numbers", "/primitives/floating-point-numbers"),
        ],
      },
    ],
    outline: { level: [2, 3] },
  },
});
