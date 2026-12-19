import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-sha-sort.mjs <reporter-app-root> <generated-sort_commits.ts>");
  process.exit(2);
}

const { sortCommits } = await import(pathToFileURL(resolve(generated)));
const root = pathToFileURL(resolve(reporterRoot) + sep);
const { finishImport } = await import(new URL("src/domain/backfill.ts", root));
const { branchRef, commitSha } = await import(new URL("src/domain/git.ts", root));
const { repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { unixSeconds } = await import(new URL("src/domain/time.ts", root));

const shas = ["0".repeat(40), "9".repeat(40), "a".repeat(40), "a".repeat(39) + "b", "f".repeat(40)];
const commits = shas.map((sha, index) => ({
  sha: commitSha(sha), committedAt: unixSeconds(100 - index),
}));
const checkpoint = {
  scope: {
    repositoryId: repositoryId("42"), branch: branchRef("main"),
    tip: commits[0].sha, cutoff: unixSeconds(200),
  },
  next: undefined, savedPages: [], mode: { kind: "replacement" },
};

const ordering = {
  compare(left, right) {
    return { $tag: left < right ? "before" : "atOrAfter" };
  },
};

function* inputs(prefix, remaining) {
  yield prefix;
  for (let i = 0; i < remaining.length; i++) {
    yield* inputs([...prefix, remaining[i]], [...remaining.slice(0, i), ...remaining.slice(i + 1)]);
  }
}

const project = history => history.map(commit => ({
  sha: commit.sha.value, committedAt: BigInt(commit.committedAt),
}));

let checked = 0;
for (const staged of inputs([], commits)) {
  const expected = finishImport({ ...checkpoint, staged });
  assert.ok(expected);
  assert.deepEqual(sortCommits(ordering, project(staged)), project(expected.history));
  checked++;
}
console.log(`Reporter and Buttermilk agree on the order of ${checked} commit lists.`);
