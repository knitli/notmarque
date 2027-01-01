#!/usr/bin/env bash
# Each extraction gets a clean output directory and an independent Cargo build.
set -euo pipefail
root=$PWD
tools=$(cd "${1:?provide the extracted Aeneas directory}" && pwd)
mode=${2:-$(bash aeneas/scope.sh)}
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
backend=$(cd "$tools/backends/lean" && lake env printenv LEAN_PATH)
summary=${GITHUB_STEP_SUMMARY:-/dev/stdout}

extract() {
  local src=$1 package=$2 entry=$3 work=$4 path
  local -a entries starts=()
  IFS=, read -ra entries <<< "$entry"
  for path in "${entries[@]}"; do
    [[ "$path" == crate::* ]] || return 1
    starts+=(--start-from "$path")
  done
  mkdir "$work"
  (
    cd "$src"
    CARGO_TARGET_DIR="$work/target" "$tools/charon" cargo --preset=aeneas --sysroot default \
      "${starts[@]}" --dest-file "$work/extracted.llbc" -- --locked -p "$package" --lib
    cd "$work"
    "$tools/aeneas" -backend lean -namespace Extracted -dest "$work" extracted.llbc
    LEAN_PATH="$work:$backend" lean -DwarningAsError=true -o Extracted.olean Extracted.lean
  )
}

check_proof() (
  cd "$1"
  export LEAN_PATH="$PWD:$root/lean/.lake/build/lib/lean:$backend"
  cp "$root/aeneas/$2" Proof.lean
  lean -DwarningAsError=true -o Proof.olean Proof.lean || {
    cat Extracted.lean
    exit 1
  }
  lean -DwarningAsError=true "$root/aeneas/Audit.lean"
)

if [[ "$mode" == smoke ]]; then
  echo 'Toolchain smoke test only. No production Rust targets registered.' >> "$summary"
  mkdir -p "$scratch/probe/src"
  printf '[package]\nname = "probe"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n' \
    > "$scratch/probe/Cargo.toml"
  echo 'pub fn echo(flag: bool) -> bool { flag }' > "$scratch/probe/src/lib.rs"
  (cd "$scratch/probe" && cargo generate-lockfile --offline)
  extract "$scratch/probe" probe crate::echo "$scratch/good"
  check_proof "$scratch/good" Smoke.lean

  echo 'pub fn echo(flag: bool) -> bool { !flag }' > "$scratch/probe/src/lib.rs"
  extract "$scratch/probe" probe crate::echo "$scratch/bad"
  if (cd "$scratch/bad" && LEAN_PATH="$PWD:$backend" lean "$root/aeneas/Smoke.lean") \
      > "$scratch/mutation.log" 2>&1; then
    echo 'The proof accepted an inverted result.' >&2
    exit 1
  fi
  grep -q 'error: Type mismatch' "$scratch/mutation.log" || { cat "$scratch/mutation.log"; exit 1; }
  echo 'Confirmed the proof rejects a changed Rust result.' >> "$summary"
  exit 0
fi

[[ "$mode" == proof ]]
(cd lean && lake --wfail build Marque)
count=0
while read -r package entry proof extra || [[ -n "$package" ]]; do
  [[ -z "$package" || "$package" == '#'* ]] && continue
  if [[ "$entry" != crate::* || "$proof" != *.lean || "$proof" == */* || -n "$extra" ]]; then
    echo "Invalid binding for $package in aeneas/targets" >&2
    exit 1
  fi
  count=$((count + 1))
  echo "Checking $package $entry against $proof"
  extract "$root" "$package" "$entry" "$scratch/$count"
  check_proof "$scratch/$count" "$proof"
  printf 'Verified %s in %s with %s.\n' "$entry" "$package" "$proof" >> "$summary"
done < aeneas/targets
(( count > 0 ))
