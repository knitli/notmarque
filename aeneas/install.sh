#!/usr/bin/env bash
# GitHub-hosted Linux x86_64. The upstream release bundles its matching Charon
# and prebuilt Lean modules. Fetch only the dependencies they import.
set -euo pipefail
dest=${1:?provide an empty installation directory}
release=nightly-2026.12.11-0a8562f
sha256=adcadafc968cbeb12ee311a0e15c9f791db27587c519640c61a0faf7a7e24f87
charon=3f69bd9f4c823f77943875ae377a43b7e2c3117a
mkdir "$dest"
curl -fsSL --retry 3 \
  "https://github.com/AeneasVerif/aeneas/releases/download/$release/aeneas-linux-x86_64.tar.gz" \
  -o "$dest/tools.tar.gz"
echo "$sha256  $dest/tools.tar.gz" | sha256sum --check -
tar -xzf "$dest/tools.tar.gz" -C "$dest"
rm "$dest/tools.tar.gz"
[[ $("$dest/aeneas" -version) == "aeneas $release" ]]
[[ $("$dest/charon" version) == *"($charon)" ]]
[[ $(<lean/lean-toolchain) == "$(<"$dest/backends/lean/lean-toolchain")" ]]

rustup toolchain install nightly-2026-11-25 --profile minimal --component rustc-dev --no-self-update
cd "$dest/backends/lean"
test -s .lake/build/lib/lean/Aeneas.olean
# Some dependencies (notably Batteries.Data.BitVec.Lemmas) are imported
# directly, outside the transitive closure of the Mathlib imports.
mapfile -t modules < <(
  grep -rhE '^[[:space:]]*(public |meta |private )*import ' Aeneas*.lean Aeneas AeneasMeta --include='*.lean' |
    grep -oE '\b(Mathlib|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient|Cli)(\.[[:alnum:]_]+)*' |
    sort -u
)
(( ${#modules[@]} > 0 ))
lake exe cache get "${modules[@]}"
