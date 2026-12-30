#!/bin/sh
# Rebuild the original local modules. Then run a graph audit and a separate kernel replay.
set -eu
cd "$(dirname "$0")"
: "${MATHPKG:?Point MATHPKG at the existing, pinned Lake packages directory.}"
: "${LEANBIN:?Point LEANBIN at the Lean 4.24.0 toolchain executable.}"
JOBS=${JOBS:-4}
export MATHPKG LEANBIN
unset BUILD PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [ -e build ]; then echo "Start from a fresh extraction without build/." >&2; exit 1; fi
case "$MATHPKG" in /*) ;; *) echo "Use an absolute path for MATHPKG." >&2; exit 1;; esac
case "$LEANBIN" in /*) ;; *) echo "Use an absolute path for LEANBIN." >&2; exit 1;; esac
python3 -B validate.py --recorded
python3 -B - <<'PYSET'
import json, os
from pathlib import Path
names = {p['name'] for p in json.loads(Path('formal/lake-manifest.json').read_text())['packages']}
for d in Path(os.environ['MATHPKG']).iterdir():
    if (d/'.lake/build/lib/lean').is_dir() and d.name not in names:
        raise SystemExit('Unexpected additional library in packages directory: ' + d.name)
PYSET
python3 -B check_sources.py --packages "$MATHPKG" > sources.log || { cat sources.log >&2; exit 1; }
tail -1 sources.log
echo "Starting clean build. Progress is written to rebuild.log."
python3 -B -u rebuild.py --packages "$MATHPKG" --lean "$LEANBIN" --jobs "$JOBS" > rebuild.log 2>&1 || { tail -25 rebuild.log >&2; exit 1; }
cp sources.log rebuild.log build/
tail -1 build/rebuild.log
python3 -B generate_audit.py --output build/Audit.lean
cmp build/Audit.lean Audit.lean
echo "Checking imported logical dependency graphs."
sh inspect.sh -t0 Audit.lean > build/audit.log 2>&1 || { tail -25 build/audit.log >&2; exit 1; }
grep '^ALL ' build/audit.log
sh inspect.sh -t0 Statements.lean > build/statements.log 2>&1 || { tail -25 build/statements.log >&2; exit 1; }
echo "Replaying declarations from the fresh build. Progress is written to build/kernel.log."
sh inspect.sh --run ReplayProof.lean external.txt < order.txt > build/kernel.log 2>&1 || { tail -25 build/kernel.log >&2; exit 1; }
python3 -B validate.py
