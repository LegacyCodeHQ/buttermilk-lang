import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-history-cutoff.mjs <reporter-app-root> <generated-filter_commit_history.ts>");
  process.exit(2);
}

const { filterCommitHistory } = await import(pathToFileURL(resolve(generated)));
const root = pathToFileURL(resolve(reporterRoot) + sep);
const { finishImport } = await import(new URL("src/domain/backfill.ts", root));
const { branchRef, commitSha } = await import(new URL("src/domain/git.ts", root));
const { repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { utcDay } = await import(new URL("src/domain/refresh/schedule.ts", root));
const { unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));

function project(commit) {
  return { sha: commit.sha.value, committedAt: BigInt(commit.committedAt) };
}

const secondsPerDay = 86_400;
const shas = ["f", "b", "a", "9"].map(digit => commitSha(digit.repeat(40)));
let checked = 0;
for (const date of ["2026-01-01", "2027-01-01", "2028-02-29"]) {
  const midnight = Date.parse(date) / 1000;
  const commits = [-1, 0, 1, secondsPerDay].map((offset, index) => ({
    sha: shas[index],
    committedAt: unixSeconds(midnight + offset),
  }));
  const day = utcDay(unixSeconds(midnight));
  const startDays = [undefined, day - 1, day, day + 1, day + 2];
  const scope = {
    repositoryId: repositoryId("42"),
    branch: branchRef("main"),
    tip: shas[0],
    cutoff: unixSeconds(midnight + 2 * secondsPerDay),
  };

  for (let mask = 0; mask < 2 ** commits.length; mask++) {
    const staged = commits.filter((_, index) => (mask & (1 << index)) !== 0);
    const input = staged.map(commit => ({
      commit: project(commit),
      day: BigInt(utcDay(commit.committedAt)),
    }));

    for (const start of startDays) {
      const checkpoint = {
        scope: start === undefined ? scope : { ...scope, fromDay: utcDayNumber(start) },
        next: undefined,
        savedPages: [],
        staged,
        mode: { kind: "replacement" },
      };
      const published = finishImport(checkpoint);
      assert.ok(published);
      const publishedShas = new Set(published.history.map(commit => commit.sha.value));
      // Reporter sorts after filtering. Recover the accepted rows in input order.
      const expected = staged.filter(commit => publishedShas.has(commit.sha.value)).map(project);
      const policy = start === undefined ? { $tag: "full" } : { $tag: "fromDay", start: BigInt(start) };
      assert.deepEqual(filterCommitHistory(input, policy), expected, `${date}, mask ${mask}, start ${start}`);
      checked++;
    }
  }
}
console.log(`Reporter and Buttermilk agree on the retained commits in ${checked} history cases.`);
