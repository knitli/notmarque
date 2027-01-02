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
  local src=$1 package=$2 entry=$3 work=$4 proof=$5 path name
  local -a entries starts=()
  IFS=, read -ra entries <<< "$entry"
  for name in "${entries[@]}"; do
    case "$name" in
      step.Builder.new) path='crate::step::Builder::new' ;;
      step.Builder.append_records) path='crate::step::Builder::append_records' ;;
      step.Builder.lengths) path='crate::step::Builder::lengths' ;;
      step.Space.new) path='crate::step::Space::new' ;;
      summary.Summary.identity) path='crate::summary::Summary::identity' ;;
      summary.Summary.impl.source) path='crate::summary::Summary::source' ;;
      summary.Summary.impl.target) path='crate::summary::Summary::target' ;;
      step.Space.Insts.CoreCmpPartialEqSpace.eq)
        path='{impl core::cmp::PartialEq for crate::step::Space}::eq' ;;
      *)
        # Charon names inherent impls with _, while Lean uses the type name.
        path=$(sed -E 's/(^|\.)[A-Z][A-Za-z0-9_]*\./\1_./' <<< "$name")
        path="crate::${path//./::}" ;;
    esac
    starts+=(--start-from "$path")
  done
  if [[ "$proof" == Assembly.lean ]]; then
    starts+=(--opaque crate::step::UnitMarker)
  fi
  mkdir "$work"
  (
    cd "$src"
    CARGO_TARGET_DIR="$work/target" "$tools/charon" cargo --preset=aeneas --sysroot default \
      "${starts[@]}" --dest-file "$work/extracted.llbc" -- --locked -p "$package" --lib
    cd "$work"
    export LEAN_PATH="$work:$backend"
    local external="$root/aeneas/${proof%.lean}.TypesExternal.lean"
    if [[ -f "$external" ]]; then
      mkdir Extracted
      "$tools/aeneas" -backend lean -split-files -namespace Extracted -dest Extracted extracted.llbc
      cp "$external" Extracted/TypesExternal.lean
      for module in TypesExternal Types Funs; do
        lean -DwarningAsError=true -o "Extracted/$module.olean" "Extracted/$module.lean"
      done
      echo 'import Extracted.Funs' > Extracted.lean
    else
      "$tools/aeneas" -backend lean -namespace Extracted -dest "$work" extracted.llbc
    fi
    lean -DwarningAsError=true -o Extracted.olean Extracted.lean
  )
}

check_proof() (
  cd "$1"
  export LEAN_PATH="$PWD:$root/lean/.lake/build/lib/lean:$backend"
  cp "$root/aeneas/$2" Proof.lean
  lean -DwarningAsError=true -o Proof.olean Proof.lean || {
    if [[ -f Extracted/Funs.lean ]]; then
      cat Extracted/Funs.lean
    else
      cat Extracted.lean
    fi
    exit 1
  }
  AENEAS_TARGETS="$3" lean -DwarningAsError=true "$root/aeneas/Audit.lean"
)

bash aeneas/test-audit.sh "$scratch/audit"

if [[ "$mode" == smoke ]]; then
  echo 'Toolchain smoke test only. No production Rust targets registered.' >> "$summary"
  mkdir -p "$scratch/probe/src"
  printf '[package]\nname = "probe"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n' \
    > "$scratch/probe/Cargo.toml"
  echo 'pub fn echo(flag: bool) -> bool { flag }' > "$scratch/probe/src/lib.rs"
  (cd "$scratch/probe" && cargo generate-lockfile --offline)
  extract "$scratch/probe" probe echo "$scratch/good" Smoke.lean
  check_proof "$scratch/good" Smoke.lean echo

  echo 'pub fn echo(flag: bool) -> bool { !flag }' > "$scratch/probe/src/lib.rs"
  extract "$scratch/probe" probe echo "$scratch/bad" Smoke.lean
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
  if [[ ! "$entry" =~ ^[a-zA-Z_][a-zA-Z0-9_]*([.,][a-zA-Z_][a-zA-Z0-9_]*)*$ || "$proof" != *.lean || "$proof" == */* || -n "$extra" ]]; then
    echo "Invalid binding for $package in aeneas/targets" >&2
    exit 1
  fi
  count=$((count + 1))
  echo "Checking $package $entry against $proof"
  extract "$root" "$package" "$entry" "$scratch/$count" "$proof"
  check_proof "$scratch/$count" "$proof" "$entry"
  printf 'Verified %s in %s with %s.\n' "$entry" "$package" "$proof" >> "$summary"
done < aeneas/targets
(( count > 0 ))
