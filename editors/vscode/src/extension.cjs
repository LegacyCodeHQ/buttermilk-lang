// Buttermilk in Cursor and VS Code: coloring from the tree-sitter grammar, through
// semantic tokens; and errors and formatting from the `buttermilk` command, which
// is the language, so the editor never decides anything about it.

const { existsSync } = require("node:fs");
const { join } = require("node:path");
const vscode = require("vscode");
const { legend, load } = require("./tokens.cjs");
const buttermilk = require("./buttermilk.cjs");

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

  // Errors: `buttermilk check` on the text as it is, shortly after each change.
  const diagnostics = vscode.languages.createDiagnosticCollection("buttermilk");
  context.subscriptions.push(diagnostics);
  let warned = false;
  const pending = new Map();

  async function checkDocument(document) {
    if (document.languageId !== "buttermilk") return;
    try {
      const errors = await buttermilk.check(executable(), document.getText());
      diagnostics.set(
        document.uri,
        errors.map((e) => {
          const start = new vscode.Position(e.line - 1, e.column - 1);
          const range =
            e.length > 0
              ? new vscode.Range(start, start.translate(0, e.length))
              : document.getWordRangeAtPosition(start) ?? new vscode.Range(start, start);
          const diagnostic = new vscode.Diagnostic(
            range,
            `${e.message}\nwrite: ${e.fix}`,
            vscode.DiagnosticSeverity.Error,
          );
          diagnostic.code = e.code;
          diagnostic.source = "buttermilk";
          return diagnostic;
        }),
      );
    } catch (error) {
      if (!warned) {
        warned = true;
        vscode.window.showWarningMessage(
          `Buttermilk: cannot run \`${executable()}\` (${error.message}). Build it with \`make lean\`, or set buttermilk.path.`,
        );
      }
    }
  }

  function later(document) {
    clearTimeout(pending.get(document.uri.toString()));
    pending.set(document.uri.toString(), setTimeout(() => checkDocument(document), 250));
  }

  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument(checkDocument),
    vscode.workspace.onDidChangeTextDocument((e) => later(e.document)),
    vscode.workspace.onDidCloseTextDocument((document) => diagnostics.delete(document.uri)),
  );
  vscode.workspace.textDocuments.forEach(checkDocument);

  // Formatting: `buttermilk fmt`, the whole document at once.
  context.subscriptions.push(
    vscode.languages.registerDocumentFormattingEditProvider(selector, {
      async provideDocumentFormattingEdits(document) {
        const text = document.getText();
        const formatted = await buttermilk.format(executable(), text);
        if (formatted === undefined || formatted === text) return [];
        const whole = new vscode.Range(document.positionAt(0), document.positionAt(text.length));
        return [vscode.TextEdit.replace(whole, formatted)];
      },
    }),
  );
}

function deactivate() {}

module.exports = { activate, deactivate };
