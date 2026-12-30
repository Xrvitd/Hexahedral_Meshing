#!/bin/bash
# Add the paper statement to an already rebuilt, unmodified proof tree.
set -euo pipefail
if [[ "$#" -lt 3 || "$#" -gt 4 ]] || [[ "$#" -eq 4 && "$4" != "--replay" ]]; then
    echo "Usage: bash check.sh /abs/bicuboid-formal /abs/.lake/packages /abs/lean [--replay]" >&2
    exit 2
fi
for p in "$1" "$2" "$3"; do
    case "$p" in *:*) echo "Paths cannot contain ':'" >&2; exit 2;; /*) ;; *) echo "Supply absolute paths" >&2; exit 2;; esac
done
base="$1"
lib="$base/build/lib"
lean="$3"
test -x "$lean"
"$lean" --version | grep -F 'version 4.24.0,'
test -s "$lib/Bridge.olean"
test -s "$lib/Cone/PlaneSide.olean"
test -s "$base/order.txt"
test -s "$base/ReplayProof.lean"
test -s "$base/external.txt"
here="$(cd "$(dirname "$0")" && pwd)"
deps="$(python3 -I -B - "$2" <<'PY'
import os,sys
from pathlib import Path
pkg = Path(sys.argv[1])
libs = [str(p.resolve()) for p in sorted(pkg.glob('*/.lake/build/lib/lean')) if p.is_dir()]
if not (pkg / 'mathlib/.lake/build/lib/lean').is_dir():
    raise SystemExit('A built mathlib is required under .lake/packages')
print(os.pathsep.join(libs))
PY
)"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
cp "$here/BoundaryInput.lean" "$temp/BoundaryInput.lean"
cd "$temp"
export LEAN_NUM_THREADS=2
export LEAN_PATH="$temp:$lib:$deps"
"$lean" -DwarningAsError=true -o BoundaryInput.olean BoundaryInput.lean | tee results.log
python3 -I -B - <<'PY'
from pathlib import Path
import re
lines=Path('results.log').read_text().splitlines()
names=[]
for line in lines:
    m=re.fullmatch(r"'HexMesh\.Cone\.Shell\.Original\.Boundary\.(\w+)' depends on axioms: \[(.*)\]",line)
    if not m or not set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Check axiom report: '+line)
    names.append(m[1])
if len(set(names)) != 10 or len(names) != 10 or names[-2:] != ['paperBounds','paper496']:
    raise SystemExit('Incomplete report')
print('Verified all ten axiom reports.')
PY
if [[ "$#" -eq 4 ]]; then
    cat "$base/order.txt" > order.txt
    echo BoundaryInput >> order.txt
    "$lean" -DwarningAsError=true --run "$base/ReplayProof.lean" "$base/external.txt" < order.txt | tee replay.log
    grep -q '^EXTERNAL 20 imports, trust level 0$' replay.log
    grep -q '^CHECKED BoundaryInput 43 declarations ' replay.log
    grep -q '^TOTAL 423 modules, 11301 local declarations, 8668 theorem declarations, ' replay.log
    echo 'Verified the extended replay.'
fi
