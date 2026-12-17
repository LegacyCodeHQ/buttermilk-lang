// A client for `buttermilk lsp`: the Language Server Protocol over the server's
// standard input and output. It only carries messages; what they say comes from
// the server. Kept apart from the editor so that tests can run it with Node alone.

const { spawn } = require("node:child_process");

/** Start `buttermilk lsp` and talk to it: requests with answers, notifications
 * both ways, and a callback when it stops. */
function start(executable, { onNotification = () => {}, onExit = () => {} } = {}) {
  const server = spawn(executable, ["lsp"]);
  let buffer = Buffer.alloc(0);
  let next = 1;
  let stopped = false;
  const waiting = new Map();

  server.stdout.on("data", (chunk) => {
    buffer = Buffer.concat([buffer, chunk]);
    for (;;) {
      const end = buffer.indexOf("\r\n\r\n");
      if (end < 0) return;
      const length = Number(buffer.subarray(0, end).toString().match(/Content-Length: (\d+)/i)[1]);
      if (buffer.length < end + 4 + length) return;
      const message = JSON.parse(buffer.subarray(end + 4, end + 4 + length).toString());
      buffer = buffer.subarray(end + 4 + length);
      if (message.id !== undefined) {
        waiting.get(message.id)?.(message);
        waiting.delete(message.id);
      } else onNotification(message.method, message.params);
    }
  });

  // A server that cannot start or stops answers every request still waiting with
  // an error, so nothing waits forever.
  const stop = (error) => {
    if (stopped) return;
    stopped = true;
    for (const answer of waiting.values()) answer({ error: { message: error } });
    waiting.clear();
    onExit(error);
  };
  server.on("error", (error) => stop(error.message));
  server.on("exit", (code) => stop(`exited with ${code}`));

  const send = (message) => {
    if (stopped) return;
    const body = JSON.stringify({ jsonrpc: "2.0", ...message });
    server.stdin.write(`Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`);
  };

  return {
    /** The server's answer to a request: `{ result }` or `{ error }`. */
    request(method, params) {
      if (stopped) return Promise.resolve({ error: { message: "the server has stopped" } });
      const id = next++;
      return new Promise((resolve) => {
        waiting.set(id, resolve);
        send({ id, method, params });
      });
    },
    notify: (method, params) => send({ method, params }),
    stop() {
      send({ id: next++, method: "shutdown" });
      send({ method: "exit" });
      server.kill();
    },
  };
}

module.exports = { start };
