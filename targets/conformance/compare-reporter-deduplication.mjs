import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-deduplication.mjs <reporter-app-root> <generated-deduplicate_commits.ts>");
  process.exit(2);
}

const { deduplicateCommits } = await import(pathToFileURL(resolve(generated)));
const root = pathToFileURL(resolve(reporterRoot) + sep);
const { finishImport } = await import(new URL("src/domain/backfill.ts", root));
const { branchRef, commitSha } = await import(new URL("src/domain/git.ts", root));
const { repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { unixSeconds } = await import(new URL("src/domain/time.ts", root));

const tip = commitSha("a".repeat(40));
const checkpoint = {
  scope: { repositoryId: repositoryId("42"), branch: branchRef("main"), tip, cutoff: unixSeconds(200) },
  next: undefined, savedPages: [], mode: { kind: "replacement" },
};
const previous = { tip, cutoff: unixSeconds(90), history: [{ sha: tip, committedAt: unixSeconds(90) }] };
const commits = ["a", "b", "c"].flatMap(sha =>
  [100, 101].map(committedAt => ({ sha: commitSha(sha.repeat(40)), committedAt: unixSeconds(committedAt) }))
);

function* inputs(prefix, remaining) {
  yield prefix;
  if (remaining === 0) return;
  for (const commit of commits) yield* inputs([...prefix, commit], remaining - 1);
}

const bySha = (left, right) => left.sha < right.sha ? -1 : left.sha > right.sha ? 1 : 0;
let checked = 0;
for (const staged of inputs([], 4)) {
  const result = finishImport({ ...checkpoint, staged }, previous);
  const input = staged.map(commit => ({ sha: commit.sha.value, committedAt: BigInt(commit.committedAt) }));
  const appended = [];
  const actual = deduplicateCommits({
    append(history, commit) {
      appended.push(commit);
      return [...history, commit];
    },
  }, input);

  if (result === previous) {
    assert.equal(actual.$tag, "timestampConflict", "Reporter kept the previous history");
  } else {
    assert.ok(result);
    assert.equal(actual.$tag, "deduplicated");
    // Reporter sorts after deduplication. Compare the same rows in the same order.
    assert.deepEqual([...actual.commits].sort(bySha),
      result.history.map(commit => ({ sha: commit.sha.value, committedAt: BigInt(commit.committedAt) })));
    assert.deepEqual(actual.commits, appended);
    assert.deepEqual(actual.commits.map(commit => commit.sha), [...new Set(input.map(commit => commit.sha))]);
  }
  checked++;
}
console.log(`Reporter and Buttermilk agree on ${checked} commit lists.`);
