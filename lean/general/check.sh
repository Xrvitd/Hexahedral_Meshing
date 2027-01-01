#!/bin/bash
# Short check: compile the three general-case modules that need no further library module
# against a finished build of the 422-module core. check.py is the full check with audit and replay.
#   lean/general/check.sh <packages> <core build lib>
#   lean/general/check.sh lean-deps/.lake/packages lean-run/bicuboid-formal/build/lib
# The core build comes from lean/prove.py (see ../README.md). Nothing is written into the repository.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
packages="$(cd "$1" && pwd)"
core="$(cd "$2" && pwd)"
lean="${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.24.0/bin/lean}"
"$lean" --version | grep -q 'version 4.24.0,' || { echo 'Lean 4.24.0 is required'; exit 2; }
out="$(mktemp -d)"
path="$out:$core"
for d in "$packages"/*/.lake/build/lib/lean; do path="$path:$d"; done
unset LEAN_SRC_PATH LEAN_SYSROOT LEAN_PACKAGE LEAN_PLUGIN_PATH LEAN_OPTIONS
mkdir -p "$out/General"
cd "$here"
for m in FreePair Visible Paired; do
  LEAN_NUM_THREADS=1 LEAN_PATH="$path" "$lean" -j1 -DwarningAsError=true -o "$out/General/$m.olean" "General/$m.lean" | tee "$out/$m.log"
  if grep -q -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$out/$m.log"; then echo "FAIL $m"; exit 1; fi
done
test "$(cat "$out"/FreePair.log "$out"/Visible.log "$out"/Paired.log | wc -l)" -eq 7 || { echo 'FAIL: seven axiom reports expected'; exit 1; }
echo 'PASS Axes.free, Sheet.free, mesh_of_view, Pairing.realizes, Pairing.mesh and Pairing.meshView'
