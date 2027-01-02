#!/usr/bin/env bash
# Run at the repository root. An empty or unavailable base forces verification.
set -euo pipefail
base=${1:-}
rust=('*.rs' ':(exclude)tests/**' ':(exclude)benches/**' ':(exclude)examples/**' ':(exclude)ci/**')
inputs=("${rust[@]}" ':(glob)**/Cargo.toml' ':(glob)**/Cargo.lock'
        ':(glob)**/.cargo/**' ':(glob)**/rust-toolchain*' ':(glob)**/charon.toml'
        .github/workflows/lean.yml aeneas/ ':(exclude)aeneas/*.md'
        lean/lean-toolchain lean/lakefile.toml lean/lakefile.lean lean/lake-manifest.json)
sources=$(git ls-files -- "${rust[@]}")
test -f aeneas/targets
if grep -q '^[[:space:]]*[^#[:space:]]' aeneas/targets; then
  mode=proof
  inputs+=(lean/Marque.lean lean/Marque/)
elif [[ -n "$sources" ]]; then
  echo 'Rust source found without a registered proof. See aeneas/README.md.' >&2
  exit 1
else
  mode=smoke
fi

if [[ -n "$base" ]] && git cat-file -e "$base^{commit}" 2>/dev/null &&
   git diff --quiet --no-renames "$base" HEAD -- "${inputs[@]}"; then
  mode=skip
fi
echo "$mode"
