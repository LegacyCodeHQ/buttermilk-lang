// The server's diagnostics for one document, as the editor shows them. An error
// that points at a related place in the same document, such as the clause a call
// broke, also marks that place, as Zed does: VS Code shows related information
// only inside the error's hover and the Problems panel.

/** Plain diagnostics for `textDocument/publishDiagnostics` params: each error, then
 * a note at each related place in the same document, linked back to its error. */
function diagnosticsFor(params) {
  return params.diagnostics.flatMap((d) => {
    const related = d.relatedInformation ?? [];
    const error = {
      severity: "error",
      range: d.range,
      message: d.message,
      code: d.code,
      source: d.source,
      related: related.map((r) => ({ uri: r.location.uri, range: r.location.range, message: r.message })),
    };
    const notes = related
      .filter((r) => r.location.uri === params.uri)
      .map((r) => ({
        severity: "information",
        range: r.location.range,
        message: `${r.message}: a call cannot meet it (${d.code})`,
        code: d.code,
        source: d.source,
        related: [{ uri: params.uri, range: d.range, message: d.message.split("\n")[0] }],
      }));
    return [error, ...notes];
  });
}

module.exports = { diagnosticsFor };
