#!/usr/bin/env bash
set -euo pipefail
audit=$PWD/aeneas/Audit.lean
mkdir "${1:?provide a fresh test directory}"
cd "$1"
export LEAN_PATH="$PWD"
cat > Extracted.lean <<'LEAN'
namespace Extracted
structure Link where
  id : Nat
def Link.join (x : Link) := x
def Cut.join (x : Nat) := x
end Extracted
LEAN
lean -o Extracted.olean Extracted.lean

check() {
  printf 'import Extracted\n%s\n' "$1" > Proof.lean
  lean -DwarningAsError=true -o Proof.olean Proof.lean
  if AENEAS_TARGETS=Link.join,Cut.join lean -DwarningAsError=true "$audit" > result 2>&1; then
    [[ -z "$2" ]] || { echo "Audit accepted missing $2" >&2; exit 1; }
  else
    if [[ -z "$2" ]] || ! grep -Fq "refines omits Extracted.$2" result; then
      cat result >&2
      exit 1
    fi
  fi
}

check 'theorem refines (x : Extracted.Link) : x = x := rfl' Link.join
check 'theorem refines (x : Extracted.Link) : x.join = x := rfl' Cut.join
check 'theorem refines (x : Extracted.Link) : x.join = x ∧ Extracted.Cut.join 0 = 0 := ⟨rfl, rfl⟩' ''

# An external type model cannot supply the implementation being verified.
mkdir Extracted
echo 'def Extracted.Manual.call (x : Nat) := x' > Extracted/TypesExternal.lean
echo 'import Extracted.TypesExternal' > Extracted/Funs.lean
echo 'import Extracted.Funs' > Extracted.lean
for module in Extracted/TypesExternal Extracted/Funs Extracted; do
  lean -o "$module.olean" "$module.lean"
done
printf 'import Extracted\ntheorem refines : Extracted.Manual.call 0 = 0 := rfl\n' > Proof.lean
lean -o Proof.olean Proof.lean
if AENEAS_TARGETS=Manual.call lean -DwarningAsError=true "$audit" > result 2>&1; then
  echo 'Audit accepted a hand-written target.' >&2
  exit 1
fi
grep -Fq 'Missing extracted target Extracted.Manual.call' result || { cat result >&2; exit 1; }
