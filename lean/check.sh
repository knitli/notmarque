#!/usr/bin/env bash
# Run from any working directory. Use --update-fixtures for an intentional change.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--update-fixtures) ;;
  *) echo "Usage: $0 [--update-fixtures]" >&2; exit 2 ;;
esac

expected=$(<lean-toolchain)
actual=$(lean --version)
if [[ "$actual" != "Lean (version ${expected#leanprover/lean4:v},"* ]]; then
  echo "Expected $expected, found $actual" >&2
  exit 1
fi
echo "$actual"
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean

tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake env lean -DwarningAsError=true --run Fixtures.lean > "$tmp"
fixture=../fixtures/edits.json
if [[ "${1:-}" == --update-fixtures ]]; then
  cp "$tmp" "$fixture"
else
  diff -u "$fixture" "$tmp"
fi

lake env lean -DwarningAsError=true Examples.lean
lake env leanchecker --fresh -v Marque
