// Colors Buttermilk files with the tree-sitter grammar, through VS Code's
// semantic tokens, so Cursor and VS Code show what editors that read tree-sitter
// show, without a second grammar to keep in step with it.

const vscode = require("vscode");
const { legend, load } = require("./tokens.cjs");

async function activate(context) {
  const { tokens } = await load();
  const semanticLegend = new vscode.SemanticTokensLegend(legend.tokenTypes, legend.tokenModifiers);
  const provider = {
    provideDocumentSemanticTokens(document) {
      const builder = new vscode.SemanticTokensBuilder(semanticLegend);
      for (const token of tokens(document.getText())) {
        const start = document.positionAt(token.offset);
        const end = document.positionAt(token.offset + token.length);
        builder.push(new vscode.Range(start, end), token.type, token.modifiers);
      }
      return builder.build();
    },
  };
  context.subscriptions.push(
    vscode.languages.registerDocumentSemanticTokensProvider(
      { language: "buttermilk" },
      provider,
      semanticLegend,
    ),
  );
}

function deactivate() {}

module.exports = { activate, deactivate };
