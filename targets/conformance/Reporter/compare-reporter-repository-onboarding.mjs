import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-repository-onboarding.mjs <reporter-app-root> <generated-repository_onboarding.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const onboarding = await import(new URL("src/domain/repository-onboarding.ts", root));
const { applyDiscovery } = await import(new URL("src/domain/repository-activity.ts", root));
const { branchRef, commitSha, repositoryName } = await import(new URL("src/domain/git.ts", root));
const { installationId, repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { refreshRequest, unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const repository = repositoryId("9007199254740993");
const installation = installationId("9007199254740992");
const otherInstallation = installationId("9007199254740993");
const first = { repositoryId: repository, installationId: installation, fullName: repositoryName("example/first") };
const renamed = { ...first, fullName: repositoryName("example/renamed") };
const transferred = { ...renamed, installationId: otherInstallation };
const other = { repositoryId: repositoryId("44"), installationId: otherInstallation, fullName: repositoryName("example/other") };
const time = value => ({ value: BigInt(value) });
const access = ({ repositoryId, installationId, fullName }) => ({ repositoryId, installationId, name: fullName });
const lastCheck = value => value === undefined ? { $tag: "noCheck" } : { $tag: "checkedOn", day: time(value) };

function project(repo) {
  const { refresh, settings } = repo;
  return {
    access: access(repo),
    monitoring: { $tag: repo.monitoring },
    settings: {
      branch: settings.branch.kind === "default" ? { $tag: "defaultBranch" } : { $tag: "specificBranch", ref: settings.branch.ref },
      history: settings.history.kind === "full" ? { $tag: "allHistory" } : { $tag: "sinceDay", day: time(settings.history.day) },
    },
    refresh: {
      repositoryId: repo.repositoryId,
      branch: refresh.trackedRef === undefined ? { $tag: "noTrackedBranch" } : { $tag: "tracked", ref: refresh.trackedRef },
      requested: BigInt(refresh.requested),
      completed: BigInt(refresh.completed),
      checked: lastCheck(refresh.lastCheckedUtcDay),
      verification: refresh.lastVerifiedTip === undefined ? { $tag: "noVerification" }
        : { $tag: "verified", sha: refresh.lastVerifiedTip.tip.value, checkedAt: time(refresh.lastVerifiedTip.checkedAt) },
    },
  };
}

const projectCatalog = catalog => [...catalog.values()].map(project);

function projectUpdate(run) {
  try {
    return { $tag: "catalogUpdated", repositories: projectCatalog(run()) };
  } catch (error) {
    assert.ok(error instanceof RangeError);
    assert.equal(error.message, "Invalid Reporter refreshRequest");
    return { $tag: "refreshRequestExhausted" };
  }
}

const registered = onboarding.registerRepository(new Map(), first).repositories.get(repository);
const configured = {
  ...registered,
  settings: { branch: { kind: "specific", ref: branchRef("refs/heads/main") }, history: { kind: "fromDay", day: utcDayNumber(3) } },
  refresh: {
    requested: refreshRequest(8), completed: refreshRequest(7), trackedRef: branchRef("refs/heads/main"), lastCheckedUtcDay: utcDayNumber(8),
    lastVerifiedTip: { tip: commitSha("a".repeat(40)), checkedAt: unixSeconds(691_200) },
  },
};
const catalogs = [new Map(), ...[
  registered, configured, { ...configured, monitoring: "unmonitored" },
  { ...configured, monitoring: "unmonitored", refresh: { ...configured.refresh, requested: refreshRequest(Number.MAX_SAFE_INTEGER) } },
].map(repo => new Map([[repo.repositoryId, repo]]))];
const attempts = [first, renamed, transferred, other].flatMap(observed => [
  { kind: "committed", access: observed }, { kind: "rolledBack", access: observed },
]);

let cases = 0;
for (const catalog of catalogs) {
  const projected = projectCatalog(catalog);
  for (const observed of [first, renamed, transferred, other]) {
    const registration = onboarding.registerRepository(catalog, observed);
    const expected = registration.firstBackfills.length === 0 ? { $tag: "alreadyRegistered" }
      : { $tag: "inserted", repo: project(registration.repositories.get(observed.repositoryId)) };
    assert.deepEqual(generated.registerRepository(projected, access(observed)), expected);
    assert.deepEqual(generated.confirmRepositoryAccess(projected, access(observed)),
      projectUpdate(() => onboarding.confirmRepositoryAccess(catalog, observed)));
    cases += 2;
  }

  for (const first of attempts) {
    for (const second of attempts) {
      const input = [first, second];
      const delivered = onboarding.applyInstallationWebhook(catalog, input);
      assert.deepEqual(generated.applyInstallationWebhook(projected, input.map(item => ({ $tag: item.kind, access: access(item.access) }))), {
        repositories: projectCatalog(delivered.repositories),
        firstBackfills: delivered.firstBackfills,
        failedRegistrations: delivered.failedRegistrations,
        disposition: { $tag: delivered.disposition === "acknowledge" ? "acknowledgeDelivery" : "retryDelivery" },
      });
      cases++;
    }
  }

  for (const observations of [[], [first, renamed, other], [transferred, first, other], [other, first, other]]) {
    const installations = observations.map(({ repositoryId, fullName, installationId }) =>
      ({ installationId, repositories: [{ repositoryId, fullName }] }));
    assert.deepEqual(generated.applyDiscovery(projected, observations.map(access)),
      projectUpdate(() => applyDiscovery(catalog, installations)));
    cases++;
  }
}
console.log(`Reporter and Buttermilk agree on ${cases} onboarding and discovery cases.`);
