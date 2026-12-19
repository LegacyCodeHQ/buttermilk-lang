import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-installation-access.mjs <reporter-app-root> <generated-installation_access.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { repositoryName } = await import(new URL("src/domain/git.ts", root));
const { installationId, repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { allowsSync, observeInstallation, removalFromDiscovery } = await import(new URL("src/domain/recovery-policy.ts", root));
const { createRefreshRequests } = await import(new URL("src/domain/refresh/state.ts", root));
const { refreshRequest } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const installation = installationId("9007199254740993");
const otherInstallation = installationId("9007199254740992");
const phases = ["active", "suspended", "awaitingVerification"];
const events = [
  ["suspended", "suspendAccess"],
  ["unsuspended", "restoreAccess"],
  ["accessVerified", "verifyAccess"],
];
const accessStates = phases.map(phase => ({ installationId: installation, phase }));

const projectAccess = access => ({ installationId: access.installationId, phase: { $tag: access.phase } });
const knownAccess = access => access === undefined
  ? { $tag: "noAccessRecord" }
  : { $tag: "accessRecord", state: projectAccess(access) };

let transitions = 0;
for (const access of accessStates) {
  for (const id of [installation, otherInstallation]) {
    for (const [event, tag] of events) {
      assert.deepEqual(
        generated.observeInstallation(projectAccess(access), id, { $tag: tag }),
        projectAccess(observeInstallation(access, id, event)),
      );
      transitions++;
    }
  }
}

let syncChecks = 0;
for (const access of [undefined, ...accessStates]) {
  for (const id of [installation, otherInstallation]) {
    assert.deepEqual(generated.allowsSync(knownAccess(access), id), {
      $tag: allowsSync(access, id) ? "syncAllowed" : "syncBlocked",
    });
    syncChecks++;
  }
}

const repository = repositoryId("91");
const otherRepository = repositoryId("92");
const discoveredLists = [[], [otherRepository], [repository, otherRepository], [otherRepository, repository, otherRepository]];
const discoveredAccess = id => ({ repositoryId: id, installationId: installation, fullName: repositoryName("example/activity") });
const refresh = createRefreshRequests({ requested: refreshRequest(4), completed: refreshRequest(3) });
const settings = { branch: { kind: "default" }, history: { kind: "full" } };
let removals = 0;

for (const id of [installation, otherInstallation]) {
  for (const monitoring of ["monitored", "unmonitored"]) {
    const repo = { ...discoveredAccess(repository), installationId: id, monitoring, refresh, settings };
    const projected = { repositoryId: repository, installationId: id, monitoring: { $tag: monitoring } };
    for (const access of [undefined, ...accessStates]) {
      for (const outcome of ["complete", "incomplete", "failed"]) {
        for (const discovered of discoveredLists) {
          const removal = removalFromDiscovery(repo, access, outcome, discovered.map(discoveredAccess));
          const expected = removal === undefined
            ? { $tag: "keepRepository" }
            : { $tag: "removeRepository", ...removal };
          assert.deepEqual(
            generated.removalFromDiscovery(projected, knownAccess(access), { $tag: outcome }, discovered),
            expected,
          );
          removals++;
        }
      }
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${transitions} installation transitions, ${syncChecks} sync checks, and ${removals} removal decisions.`);
