"""Compile and audit the proof of the 488-cell bound on top of a finished core build.

prove.py runs this script. All objects go to a temporary folder. The core build,
the paper statement and this folder are only read.
"""

import argparse
import os
import re
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STATEMENT = HERE.parent / "statement" / "BoundaryInput.lean"
SOURCES = {f"S488.{p.stem}": p for p in sorted((HERE / "S488").glob("*.lean"))}
SOURCES["BoundaryInput"] = STATEMENT
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ESCAPES = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|partial|opaque|implemented_by|extern|csimp"
    r"|skipKernelTC)\b"
)
BOUNDARY = "HexMesh.Cone.Shell.Original.Boundary."


def levels():
    """Group the modules so that each group imports only earlier groups."""
    needs = {
        name: set(re.findall(r"^import (\S+)$", path.read_text(encoding="utf-8"), re.M))
        & SOURCES.keys()
        for name, path in SOURCES.items()
    }
    done, out = set(), []
    while len(done) < len(needs):
        group = sorted(n for n in needs if n not in done and needs[n] <= done)
        if not group:
            raise SystemExit("The new modules import each other in a cycle.")
        out.append(group)
        done.update(group)
    return out


def scan():
    for path in SOURCES.values():
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if ESCAPES.search(line):
                raise SystemExit(f"{path}:{i}: {line}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path, help="finished bicuboid-formal build, made by prove.py")
    p.add_argument("packages", type=Path, help=".lake/packages folder made by prepare.py")
    p.add_argument("lean", type=Path, help="Lean 4.24.0 binary")
    p.add_argument("--jobs", type=int, choices=range(1, 7), default=3)
    p.add_argument(
        "--replay",
        action="store_true",
        help="also send the core, the statement and the new modules through the kernel",
    )
    a = p.parse_args()
    base, packages, lean = (x.resolve() for x in (a.base, a.packages, a.lean))
    lib = base / "build" / "lib"
    if not (lib / "Bridge.olean").is_file():
        p.error("No finished core build in the first folder.")
    if "version 4.24.0," not in sp.check_output([lean, "--version"], text=True):
        p.error("Lean 4.24.0 is required.")
    scan()
    order = levels()
    with TemporaryDirectory(prefix="bound488-") as tmp:
        work = Path(tmp).resolve()
        (work / "S488").mkdir()
        for name, path in SOURCES.items():
            (work / (name.replace(".", "/") + ".lean")).write_bytes(path.read_bytes())
        found = [work, lib, *sorted(packages.glob("*/.lake/build/lib/lean"))]
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, found)), LEAN_NUM_THREADS="1")

        def run(*args, **options):
            command = [lean, "-DwarningAsError=true", *args]
            return sp.run(command, cwd=work, env=env, capture_output=True, text=True, **options)

        def build(name):
            stem = name.replace(".", "/")
            r = run("-j1", "-o", stem + ".olean", stem + ".lean")
            return name, r.returncode, r.stdout + r.stderr

        reports = {}
        with ThreadPoolExecutor(a.jobs) as pool:
            for group in order:
                for name, code, text in pool.map(build, group):
                    if code:
                        raise SystemExit(f"{name} does not compile\n{text}")
                    for line in text.splitlines():
                        m = re.fullmatch(r"'(\S+)' depends on axioms: \[(.*)\]", line)
                        if not m or not set(m[2].split(", ")) <= AXIOMS:
                            raise SystemExit(f"Unexpected message from {name}: {line}")
                        reports[m[1]] = m[2]
                    print("COMPILED", name, flush=True)
        if not {BOUNDARY + "paper488", BOUNDARY + "paper482"} <= reports.keys():
            raise SystemExit("A final theorem has no axiom report.")
        print(f"Verified {len(reports)} axiom reports.")
        r = run("-j1", str(HERE / "Audit.lean"))
        print(r.stdout + r.stderr, end="", flush=True)
        heads = [line.split()[0] for line in r.stdout.splitlines() if line[:1].isupper()]
        if r.returncode or heads != ["NEW", "SAME", "FLAT", "USES"]:
            raise SystemExit("The audit failed.")
        if a.replay:
            names = (base / "order.txt").read_text().split() + [n for g in order for n in g]
            r = run(
                "--run",
                str(base / "ReplayProof.lean"),
                str(base / "external.txt"),
                input="\n".join(names) + "\n",
            )
            rows = r.stdout.splitlines()
            own = tuple(f"CHECKED {n} " for n in SOURCES)
            print(*(x for x in rows if x.startswith(("EXTERNAL", "TOTAL", *own))), sep="\n")
            wanted = (
                "EXTERNAL 20 imports, trust level 0",
                "CHECKED BoundaryInput 43 declarations ",
                "TOTAL 433 modules, 11488 local declarations, 8800 theorem declarations, ",
            )
            if r.returncode or not all(any(x.startswith(w) for x in rows) for w in wanted):
                raise SystemExit(f"The kernel replay failed.\n{r.stderr[-3000:]}")
            print("Verified the extended replay.")
    print("PASS paper488 and paper482")


if __name__ == "__main__":
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.12 with assertions enabled.")
    main()
