"""Rebuild the proof and replay the final theorems in a fresh working tree."""

import argparse
import os
import shutil
import subprocess as sp
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE / "bicuboid-formal"
PAPER = HERE / "statement"
GENERAL = HERE / "general"
BOUND = HERE / "bound488"


@contextmanager
def environment(packages, jobs, lean):
    env = os.environ.copy()
    for key in (
        "PYTHONOPTIMIZE",
        "PYTHONHOME",
        "PYTHONPATH",
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LEAN_SYSROOT",
        "LEAN_PACKAGE",
        "LEAN_PLUGIN_PATH",
        "LEAN_OPTIONS",
        "BUILD",
    ):
        env.pop(key, None)
    if not lean:
        lean = sp.check_output(
            ["elan", "which", "lean"], cwd=BASE / "formal", text=True, env=env
        ).strip()
    lean = str(Path(lean).resolve(strict=True))
    version = sp.check_output([lean, "--version"], text=True, env=env).strip()
    if "version 4.24.0," not in version:
        raise SystemExit(f"Expected Lean 4.24.0, got {version}")
    print(version, flush=True)
    # The archived shell scripts invoke python3. Use the caller's Python even
    # on systems where /usr/bin/python3 is older. Nothing is installed globally.
    with tempfile.TemporaryDirectory(prefix="bicuboid-bin-") as tmp:
        (Path(tmp) / "python3").symlink_to(sys.executable)
        env.update(
            MATHPKG=str(packages),
            LEANBIN=lean,
            JOBS=str(jobs),
            PYTHONDONTWRITEBYTECODE="1",
            PATH=tmp + os.pathsep + env["PATH"],
        )
        yield env


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--packages",
        type=Path,
        default=os.environ.get("MATHPKG"),
        help="external .lake/packages folder created by prepare.py",
    )
    p.add_argument(
        "--lean",
        type=Path,
        default=os.environ.get("LEANBIN"),
        help="explicit Lean 4.24.0 binary, otherwise resolved by elan",
    )
    p.add_argument(
        "--work", required=True, type=Path, help="fresh folder outside the source archive"
    )
    p.add_argument("--jobs", default=3, type=int, choices=range(1, 7))
    p.add_argument(
        "--statement-only",
        action="store_true",
        help="validate an existing full build from this release, then replay the theorems",
    )
    a = p.parse_args()
    if not __debug__ or sys.version_info < (3, 10):
        p.error("Use Python 3.12 with assertions enabled.")
    if not a.packages or not (a.packages / "mathlib/.lake/build/lib/lean").is_dir():
        p.error("First run prepare.py, then pass --packages ../lean-deps/.lake/packages")
    work = a.work.resolve()
    packages = a.packages.resolve()
    if work.is_relative_to(HERE.parent) or any(":" in str(x) for x in (work, packages, HERE)):
        p.error("Use a work folder outside this repository and paths without colons.")
    if not a.statement_only and work.exists():
        p.error("Choose a new --work folder. Existing files are never overwritten.")
    target = work / "bicuboid-formal"
    if a.statement_only and not (target / "build/lib/Bridge.olean").is_file():
        p.error("No complete build in --work. Omit --statement-only and choose a fresh path.")
    py = [sys.executable, "-B"]
    with environment(packages, a.jobs, a.lean) as env:

        def run(cwd, *cmd):
            sp.run(cmd, cwd=cwd, env=env, check=True)

        run(BASE, *py, "check_sources.py", "--packages", str(packages))
        if a.statement_only:
            if (target / "SHA256SUMS").read_bytes() != (BASE / "SHA256SUMS").read_bytes():
                raise SystemExit("Existing build has a different source manifest.")
            run(target, *py, "validate.py")
        else:
            print("Build progress:", target / "rebuild.log", flush=True)
            work.mkdir(parents=True)
            shutil.copytree(
                BASE, target, ignore=shutil.ignore_patterns("__pycache__", ".lake", "build")
            )
            run(target, "sh", "verify.sh")
        tools = (str(target), str(packages), env["LEANBIN"])
        run(PAPER, "bash", "check.sh", *tools)
        print("Adding the 488-cell bound and rechecking all 433 modules.", flush=True)
        run(BOUND, *py, "check.py", *tools, "--jobs", str(a.jobs), "--replay")
        print("PASS paperBounds, paper496, paper488 and paper482", flush=True)
        print("Adding the general case and replaying it with the core.", flush=True)
        run(GENERAL, *py, "check.py", *tools, "--jobs", str(a.jobs), "--replay")


if __name__ == "__main__":
    main()
