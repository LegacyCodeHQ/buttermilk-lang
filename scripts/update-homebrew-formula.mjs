import { readFileSync, writeFileSync } from "node:fs";

const [version, releasePath, formulaPath] = process.argv.slice(2);
const stableVersion = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;
if (!stableVersion.test(version ?? "") || !releasePath || !formulaPath) {
  throw new Error("usage: node scripts/update-homebrew-formula.mjs <version> <release.json> <formula.rb>");
}

const release = JSON.parse(readFileSync(releasePath, "utf8"));
if (release.tag_name !== `buttermilk/v${version}` || release.draft || !release.published_at) {
  throw new Error(`No published CLI release matching buttermilk/v${version}`);
}

const formula = readFileSync(formulaPath, "utf8");
const lines = formula.split("\n");
const versionLine = lines.findIndex((line) => /^  version "[^"\n]+"$/.test(line));
const previousVersion = lines[versionLine]?.split('"')[1];
if (!stableVersion.test(previousVersion ?? "")) {
  throw new Error("Expected the formula to declare a stable version");
}
if (version.localeCompare(previousVersion, "en", { numeric: true }) < 0) {
  throw new Error(`Refusing to downgrade the formula from ${previousVersion} to ${version}`);
}

const releaseUrl = "https://github.com/LegacyCodeHQ/buttermilk-lang/releases/download/buttermilk";
for (const platform of ["darwin-arm64", "darwin-x64", "linux-arm64", "linux-x64"]) {
  const name = `buttermilk-${version}-${platform}.tar.gz`;
  const url = `${releaseUrl}/v${version}/${name}`;
  const asset = release.assets.find((entry) => entry.name === name);
  if (asset?.browser_download_url !== url || !/^sha256:[a-f0-9]{64}$/.test(asset.digest ?? "")) {
    throw new Error(`Missing release URL or SHA-256 digest for ${name}`);
  }

  const oldUrl = `${releaseUrl}/v${previousVersion}/buttermilk-${previousVersion}-${platform}.tar.gz`;
  const urlLine = `      url "${oldUrl}"`;
  const index = lines.indexOf(urlLine);
  if (index < 0 || index !== lines.lastIndexOf(urlLine) || !/^      sha256 "[a-f0-9]{64}"$/.test(lines[index + 1])) {
    throw new Error(`Unexpected formula URL or checksum for ${platform}`);
  }
  lines[index] = `      url "${url}"`;
  lines[index + 1] = `      sha256 "${asset.digest.slice("sha256:".length)}"`;
}

lines[versionLine] = `  version "${version}"`;
const updatedFormula = lines.join("\n");
if (updatedFormula === formula) {
  console.log(`The Homebrew formula already matches ${version}`);
} else if (previousVersion === version) {
  throw new Error(`Release assets changed for the already-published Homebrew version ${version}`);
} else {
  writeFileSync(formulaPath, updatedFormula);
  console.log(`Updated the Homebrew formula from ${previousVersion} to ${version}`);
}
