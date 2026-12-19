import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPublication, generatedSort] = process.argv.slice(2);
if (!reporterRoot || !generatedPublication || !generatedSort) {
  console.error("usage: node compare-reporter-publication.mjs <reporter-app-root> <generated-finish_import.ts> <generated-sort_commits.ts>");
  process.exit(2);
}

const { finishImport } = await import(pathToFileURL(resolve(generatedPublication)));
const { sortCommits } = await import(pathToFileURL(resolve(generatedSort)));
const root = pathToFileURL(resolve(reporterRoot) + sep);
const { finishImport: reporterFinish } = await import(new URL("src/domain/backfill.ts", root));
const { branchRef, commitSha } = await import(new URL("src/domain/git.ts", root));
const { repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));

function projectCommit(commit) {
  return { sha: commit.sha.value, committedAt: BigInt(commit.committedAt) };
}

function projectPublication(publication) {
  if (publication === undefined) return { $tag: "noPublication" };
  return {
    $tag: "published",
    tip: publication.tip.value,
    cutoff: BigInt(publication.cutoff),
    commits: publication.history.map(projectCommit),
  };
}

const shas = Object.fromEntries(["0", "a", "b", "f"].map(digit => [digit, commitSha(digit.repeat(40))]));
const past = { sha: shas.f, committedAt: unixSeconds(86_399) };
const boundary = { sha: shas.a, committedAt: unixSeconds(86_400) };
const later = { sha: shas["0"], committedAt: unixSeconds(86_401) };
const oldConflict = { ...past, committedAt: unixSeconds(86_398) };
const recentConflict = { ...boundary, committedAt: unixSeconds(86_401) };
const stagedLists = [[], [later], [boundary, later], [boundary, boundary], [past, oldConflict], [oldConflict], [recentConflict]];

const cutoff = unixSeconds(200_000);
const baseCutoffs = [199_998, 199_999, 200_000].map(unixSeconds);
const priorCutoffs = [199_999, 200_000, 200_001].map(unixSeconds);
const priorPublications = [
  undefined,
  ...[shas.a, shas.b].flatMap(tip => priorCutoffs.map(cutoff => ({ tip, cutoff, history: [boundary, past] }))),
];
const modes = [
  { kind: "replacement" },
  ...[shas.a, shas.b].flatMap(baseTip => baseCutoffs.map(baseCutoff => ({ kind: "incremental", baseTip, baseCutoff }))),
];
const scope = { repositoryId: repositoryId("42"), branch: branchRef("main"), tip: shas["0"], cutoff };
const order = {
  compare(left, right) {
    return { $tag: left < right ? "before" : "atOrAfter" };
  },
};

let checked = 0;
let publications = 0;
for (const next of [undefined, "https://example.test/next"]) {
  for (const previous of priorPublications) {
    for (const mode of modes) {
      for (const staged of stagedLists) {
        for (const fromDay of [undefined, utcDayNumber(1)]) {
          const checkpoint = { scope: { ...scope, fromDay }, next, savedPages: [], staged, mode };
          const expected = reporterFinish(checkpoint, previous);
          const previousInput = projectPublication(previous);
          const input = {
            progress: { $tag: next === undefined ? "complete" : "pagesRemaining" },
            mode: mode.kind === "replacement"
              ? { $tag: "replacement" }
              : { $tag: "incremental", baseTip: mode.baseTip.value, baseCutoff: BigInt(mode.baseCutoff) },
            tip: scope.tip.value,
            cutoff: BigInt(cutoff),
            scope: fromDay === undefined ? { $tag: "full" } : { $tag: "fromDay", start: { value: BigInt(fromDay) } },
            staged: staged.map(projectCommit),
          };
          let orderCalls = 0;
          const actual = finishImport({
            sort(commits) {
              orderCalls++;
              return sortCommits(order, commits);
            },
          }, input, previousInput);

          const publishes = expected !== previous;
          const label = `publication case ${checked + 1}`;
          assert.deepEqual(actual, projectPublication(expected), label);
          assert.equal(orderCalls, Number(publishes), `${label} ordering call count`);
          if (publishes) publications++;
          else assert.equal(actual, previousInput, `${label} should retain the previous result`);
          checked++;
        }
      }
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${checked} cases, including ${publications} new publications.`);
