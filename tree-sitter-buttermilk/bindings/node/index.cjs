const path = require("node:path");
const loadBinding = require("node-gyp-build");

const binding = loadBinding(path.join(__dirname, "../.."));
binding.name = "buttermilk";
binding.nodeTypeInfo = require("../../src/node-types.json");

module.exports = binding;
