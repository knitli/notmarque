#!/usr/bin/env bash
# Exercise the same two-tree comparison used for PRs, merge groups and pushes.
set -euo pipefail
scope=$PWD/aeneas/scope.sh
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
git init -q
mkdir -p aeneas lean/Marque src tests .github/workflows
touch aeneas/targets

snapshot() {
  git add -A
  git -c user.name=Test -c user.email=test@example.invalid -c commit.gpgsign=false commit -qm test
}

expect() {
  local actual
  actual=$(bash "$scope" "$2")
  if [[ "$actual" != "$1" ]]; then
    echo "Expected $1, got $actual for this change" >&2
    git diff --name-only "$2" HEAD >&2
    exit 1
  fi
}

snapshot
expect smoke ''
expect smoke 0000000000000000000000000000000000000000
mkdir ci
touch ci/lean.rs ci/Cargo.toml ci/Cargo.lock
touch README.md tests/test.rs lean/Marque/Example.lean .github/workflows/ci.yml
snapshot
expect skip HEAD^
touch .github/workflows/lean.yml
snapshot
expect smoke HEAD^
touch src/lib.rs
snapshot
if bash "$scope" HEAD^ > "$scratch/output" 2>&1; then
  echo 'Missing production proof went undetected' >&2
  exit 1
fi
grep -q 'without a registered proof' "$scratch/output"
rm "$scratch/output"
echo 'sample crate::example Example.lean' > aeneas/targets
snapshot
expect proof HEAD^
for path in src/lib.rs Cargo.toml Cargo.lock rust-toolchain.toml lean/Marque/Example.lean \
            lean/lean-toolchain aeneas/Example.lean aeneas/check.sh; do
  echo changed >> "$path"
  snapshot
  expect proof HEAD^
done
echo test >> ci/lean.rs
echo test >> ci/Cargo.toml
echo test >> ci/Cargo.lock
snapshot
expect skip HEAD^
echo docs > aeneas/README.md
snapshot
expect skip HEAD^
git mv src/lib.rs tests/moved.rs
snapshot
expect proof HEAD^
