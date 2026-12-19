// Buttermilk in Cursor and VS Code: coloring from the tree-sitter grammar, through
// semantic tokens; and everything else from `buttermilk lsp`, the language server
// built into the `buttermilk` command, which is the language, so the editor never
// decides anything about it.

const { existsSync } = require("node:fs");
const { join } = require("node:path");
const vscode = require("vscode");
const { legend, load } = require("./tokens.cjs");
const lsp = require("./lsp.cjs");
const facts = require("./facts.cjs");
const { diagnosticsFor } = require("./diagnostics.cjs");

/** The `buttermilk` executable: the setting, else the one built in a workspace
 * folder that is this repository, else the one on the PATH. */
function executable() {
  const configured = vscode.workspace.getConfiguration("buttermilk").get("path");
  if (configured) return configured;
  for (const folder of vscode.workspace.workspaceFolders ?? []) {
    const built = join(folder.uri.fsPath, "lean", ".lake", "build", "bin", "buttermilk");
    if (existsSync(built)) return built;
  }
  return "buttermilk";
}

// The protocol's positions are VS Code's: lines from 0, columns in UTF-16 units.
const position = (p) => new vscode.Position(p.line, p.character);
const range = (r) => new vscode.Range(position(r.start), position(r.end));
const location = (l) => new vscode.Location(vscode.Uri.parse(l.uri), range(l.range));
const at = (document, p) => ({
  textDocument: { uri: document.uri.toString() },
  position: { line: p.line, character: p.character },
});

async function activate(context) {
  const { tokens } = await load();
  const semanticLegend = new vscode.SemanticTokensLegend(legend.tokenTypes, legend.tokenModifiers);
  const selector = { language: "buttermilk" };

  context.subscriptions.push(
    vscode.languages.registerDocumentSemanticTokensProvider(
      selector,
      {
        provideDocumentSemanticTokens(document) {
          const builder = new vscode.SemanticTokensBuilder(semanticLegend);
          for (const token of tokens(document.getText())) {
            const start = document.positionAt(token.offset);
            const end = document.positionAt(token.offset + token.length);
            builder.push(new vscode.Range(start, end), token.type, token.modifiers);
          }
          return builder.build();
        },
      },
      semanticLegend,
    ),
  );

  // The server: errors arrive as it reads each change; the rest it answers.
  const diagnostics = vscode.languages.createDiagnosticCollection("buttermilk");
  context.subscriptions.push(diagnostics);
  const server = lsp.start(executable(), {
    onNotification(method, params) {
      if (method !== "textDocument/publishDiagnostics") return;
      diagnostics.set(
        vscode.Uri.parse(params.uri),
        diagnosticsFor(params).map((d) => {
          const severity = d.severity === "error" ? vscode.DiagnosticSeverity.Error : vscode.DiagnosticSeverity.Information;
          const diagnostic = new vscode.Diagnostic(range(d.range), d.message, severity);
          diagnostic.code = d.code;
          diagnostic.source = d.source;
          diagnostic.relatedInformation = d.related.map(
            (r) => new vscode.DiagnosticRelatedInformation(location(r), r.message),
          );
          return diagnostic;
        }),
      );
    },
    onExit(reason) {
      vscode.window.showWarningMessage(
        `Buttermilk: \`${executable()} lsp\` stopped (${reason}). Build it with \`make lean\`, or set buttermilk.path, then reload the window.`,
      );
    },
  });
  context.subscriptions.push({ dispose: () => server.stop() });
  const ready = server.request("initialize", { processId: process.pid, capabilities: {} }).then(() => {
    server.notify("initialized", {});
  });

  // Each Buttermilk document, in full, as it is opened, changed and closed.
  const open = new Map();
  async function opened(document) {
    if (document.languageId !== "buttermilk") return;
    await ready;
    open.set(document.uri.toString(), document.version);
    server.notify("textDocument/didOpen", {
      textDocument: {
        uri: document.uri.toString(),
        languageId: "buttermilk",
        version: document.version,
        text: document.getText(),
      },
    });
  }
  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument(opened),
    vscode.workspace.onDidChangeTextDocument(async ({ document }) => {
      if (!open.has(document.uri.toString())) return;
      await ready;
      server.notify("textDocument/didChange", {
        textDocument: { uri: document.uri.toString(), version: document.version },
        contentChanges: [{ text: document.getText() }],
      });
    }),
    vscode.workspace.onDidCloseTextDocument(async (document) => {
      if (!open.delete(document.uri.toString())) return;
      await ready;
      server.notify("textDocument/didClose", { textDocument: { uri: document.uri.toString() } });
      diagnostics.delete(document.uri);
    }),
  );
  vscode.workspace.textDocuments.forEach(opened);

  /** The server's result for a request, or undefined if it has none. */
  async function ask(method, params) {
    await ready;
    const answer = await server.request(method, params);
    return answer.result ?? undefined;
  }

  context.subscriptions.push(
    vscode.languages.registerDocumentHighlightProvider(selector, {
      async provideDocumentHighlights(document, p) {
        const result = await ask("textDocument/documentHighlight", at(document, p));
        return result?.map((h) => new vscode.DocumentHighlight(range(h.range)));
      },
    }),
    vscode.languages.registerDefinitionProvider(selector, {
      async provideDefinition(document, p) {
        const result = await ask("textDocument/definition", at(document, p));
        return result && location(result);
      },
    }),
    vscode.languages.registerTypeDefinitionProvider(selector, {
      async provideTypeDefinition(document, p) {
        const result = await ask("textDocument/typeDefinition", at(document, p));
        return result && location(result);
      },
    }),
    vscode.languages.registerReferenceProvider(selector, {
      async provideReferences(document, p, context) {
        const result = await ask("textDocument/references", {
          ...at(document, p),
          context: { includeDeclaration: context.includeDeclaration },
        });
        return result?.map(location);
      },
    }),
    vscode.languages.registerRenameProvider(selector, {
      async provideRenameEdits(document, p, newName) {
        const result = await ask("textDocument/rename", { ...at(document, p), newName });
        if (!result) throw new Error("This cannot be renamed.");
        const edit = new vscode.WorkspaceEdit();
        for (const [uri, edits] of Object.entries(result.changes)) {
          for (const e of edits) edit.replace(vscode.Uri.parse(uri), range(e.range), e.newText);
        }
        return edit;
      },
    }),
    vscode.languages.registerHoverProvider(selector, {
      async provideHover(document, p) {
        const result = await ask("textDocument/hover", at(document, p));
        return result && new vscode.Hover(new vscode.MarkdownString(result.contents.value));
      },
    }),
    vscode.languages.registerInlayHintsProvider(selector, {
      async provideInlayHints(document, r) {
        const result = await ask("textDocument/inlayHint", {
          textDocument: { uri: document.uri.toString() },
          range: { start: { line: r.start.line, character: r.start.character }, end: { line: r.end.line, character: r.end.character } },
        });
        return result?.map((h) => {
          const kind = h.kind === 2 ? vscode.InlayHintKind.Parameter : h.kind === 1 ? vscode.InlayHintKind.Type : undefined;
          const hint = new vscode.InlayHint(new vscode.Position(h.position.line, h.position.character), h.label, kind);
          hint.paddingRight = h.paddingRight ?? false;
          hint.paddingLeft = h.paddingLeft ?? false;
          if (h.tooltip) hint.tooltip = h.tooltip;
          return hint;
        });
      },
    }),
    vscode.commands.registerCommand("buttermilk.showFacts", () => showFacts()),
    vscode.languages.registerDocumentFormattingEditProvider(selector, {
      async provideDocumentFormattingEdits(document) {
        const result = await ask("textDocument/formatting", { textDocument: { uri: document.uri.toString() }, options: {} });
        return result?.map((e) => vscode.TextEdit.replace(range(e.range), e.newText));
      },
    }),
  );

  // The verifier's view of the cursor, beside the editor, following it as it moves
  // and as the text changes.
  let panel;
  let shown = 0;
  async function refresh() {
    const editor = vscode.window.activeTextEditor;
    if (!panel || editor?.document.languageId !== "buttermilk") return;
    const asked = ++shown;
    const result = await ask("buttermilk/facts", at(editor.document, editor.selection.active));
    if (panel && asked === shown) panel.webview.html = facts.page(facts.render(result));
  }
  function showFacts() {
    if (panel) return panel.reveal(vscode.ViewColumn.Beside, true);
    panel = vscode.window.createWebviewPanel("buttermilkFacts", "Buttermilk: Facts",
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true });
    panel.onDidDispose(() => (panel = undefined));
    refresh();
  }
  context.subscriptions.push(
    vscode.window.onDidChangeTextEditorSelection(refresh),
    vscode.window.onDidChangeActiveTextEditor(refresh),
    vscode.workspace.onDidChangeTextDocument(() => setTimeout(refresh, 50)),
  );
}

function deactivate() {}

module.exports = { activate, deactivate };
