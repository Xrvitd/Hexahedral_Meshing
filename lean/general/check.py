"""Compile, audit and replay the general case on top of a finished core build.

prove.py runs this script. All objects go to a temporary folder. The core build and this
folder are only read.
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
SOURCES = {f"General.{p.stem}": p for p in sorted((HERE / "General").glob("*.lean"))}
# Library modules that the core does not import. prepare.py fetches them.
EXTRA = (HERE / "external.txt").read_text(encoding="utf-8").split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ESCAPES = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|partial|opaque|implemented_by|extern|csimp"
    r"|skipKernelTC|trustCompiler|bv_decide|elab|macro|macro_rules|syntax|run_tac|run_meta"
    r"|run_elab|set_option)\b|#(eval|reduce|guard_msgs)\b"
)
FINAL = [
    "HexMesh.Cone.Axes.free",
    "HexMesh.Cone.Shell.Sheet.free",
    "HexMesh.Cone.General.Pairing.realizes",
    "HexMesh.Cone.General.Pairing.mesh",
    "HexMesh.Cone.General.Pairing.meshView",
    "HexMesh.Cone.General.mesh_of_view",
    "HexMesh.Cone.General.Gluing.matching",
    "HexMesh.Cone.General.Surface.fourCut",
    "HexMesh.Cone.General.relabel",
    "HexMesh.Cone.General.Surface.Star.realizes",
    "HexMesh.Cone.General.Surface.Star.mesh",
    "HexMesh.Cone.General.Surface.Star.meshView",
    "HexMesh.Cone.General.glue",
    "HexMesh.Cone.General.cells",
    "HexMesh.Cone.General.cellsView",
    "HexMesh.Cone.General.Cube.realizes",
    "HexMesh.Cone.General.Cube.mesh",
    "HexMesh.Cone.General.Cube.meshView",
]
STATEMENTS = 10
# The numbers of the kernel replay. The 422 core modules alone have 11258 and 8633.
REPLAY = (
    "EXTERNAL 23 imports, trust level 0",
    "TOTAL 431 modules, 11534 local declarations, 8822 theorem declarations, ",
)


def levels(core):
    """Group the modules so that each group imports only earlier groups."""
    needs = {}
    for name, path in SOURCES.items():
        found = set(re.findall(r"^import (\S+)$", path.read_text(encoding="utf-8"), re.M))
        other = found - SOURCES.keys() - core - set(EXTRA)
        if other:
            raise SystemExit(f"{name} imports {sorted(other)}")
        needs[name] = found & SOURCES.keys()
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
        help="also send the core and the new modules through the kernel",
    )
    a = p.parse_args()
    base, packages, lean = (x.resolve() for x in (a.base, a.packages, a.lean))
    lib = base / "build" / "lib"
    if not (lib / "Bridge.olean").is_file():
        p.error("No finished core build in the first folder.")
    if "version 4.24.0," not in sp.check_output([lean, "--version"], text=True):
        p.error("Lean 4.24.0 is required.")
    built = packages / "mathlib/.lake/build/lib/lean"
    missing = [m for m in EXTRA if not (built / (m.replace(".", "/") + ".olean")).is_file()]
    if missing:
        p.error(f"Run prepare.py again. It has to fetch {', '.join(missing)}.")
    scan()
    core = (base / "order.txt").read_text().split()
    order = levels(set(core) | set((base / "external.txt").read_text().split()))
    with TemporaryDirectory(prefix="general-") as tmp:
        work = Path(tmp).resolve()
        (work / "General").mkdir()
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
        if not set(FINAL) <= reports.keys():
            raise SystemExit("A final theorem has no axiom report.")
        print(f"Verified {len(reports)} axiom reports.")
        r = run("-j1", str(HERE / "Audit.lean"))
        print(r.stdout + r.stderr, end="", flush=True)
        rows = r.stdout.splitlines()
        heads = [x.split()[0] for x in rows if x.startswith(("NEW ", "STATEMENT ", "USES "))]
        if r.returncode or r.stderr or heads != ["NEW", *["STATEMENT"] * STATEMENTS, "USES"]:
            raise SystemExit("The audit failed.")
        if a.replay:
            names = core + [n for g in order for n in g]
            external = work / "external.txt"
            external.write_text((base / "external.txt").read_text() + "\n".join(EXTRA) + "\n")
            r = run(
                "--run",
                str(base / "ReplayProof.lean"),
                str(external),
                input="\n".join(names) + "\n",
            )
            rows = r.stdout.splitlines()
            own = tuple(f"CHECKED {n} " for n in SOURCES)
            print(*(x for x in rows if x.startswith(("EXTERNAL", "TOTAL", *own))), sep="\n")
            if r.returncode or not all(any(x.startswith(w) for x in rows) for w in REPLAY):
                raise SystemExit(f"The kernel replay failed.\n{r.stderr[-3000:]}")
            print("Verified the replay of the core with the general case.")
    print("PASS the general case: Star.realizes, Star.mesh, Star.meshView, glue, cells and cellsView")


if __name__ == "__main__":
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.12 with assertions enabled.")
    main()
