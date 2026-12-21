import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { referenceMatches } from "./match-reference.mjs";

const [target, path, output, ...required] = process.argv.slice(2);
try {
  const program = JSON.parse(readFileSync(path, "utf8"));
  const refs = referenceMatches(target, program, required);
  if (target === "go") {
    writeFileSync(output, JSON.stringify(refs));
  } else {
    mkdirSync(output, { recursive: true });
    const rows = refs.map(({ file, name, source }, index) => {
      const fileName = `ref${index}.java`;
      writeFileSync(join(output, fileName), `class Reference {\n${source}\n}\n`);
      return `${file}\t${name}\t${fileName}`;
    });
    writeFileSync(join(output, "manifest"), rows.join("\n"));
  }
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
