"""Get only the pinned packages for this proof, in a separate Lake workspace."""

import argparse
import json
import os
import re
import shutil
import subprocess as sp
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE / "bicuboid-formal"
CONFIG = BASE / "formal"
PACKAGES = json.loads((CONFIG / "lake-manifest.json").read_text())["packages"]
CONFIGS = ["lake-manifest.json", "lean-toolchain", "lakefile.toml"]


def call(cwd, *args):
    sp.run(args, cwd=cwd, check=True)


def fetch(parent, package):
    url, rev, name = (package[key] for key in ("url", "rev", "name"))
    if (
        not re.fullmatch(r"https://github\.com/leanprover(?:-community)?/[\w.-]+", url)
        or not re.fullmatch("[a-f0-9]{40}", rev)
        or not re.fullmatch("[A-Za-z0-9_-]+", name)
    ):
        raise SystemExit("Unexpected lockfile entry")
    path = parent / name
    if not path.exists():
        path.mkdir()
        call(path, "git", "init", "-q")
        call(path, "git", "remote", "add", "origin", url)
    origin = sp.check_output(["git", "remote", "get-url", "origin"], cwd=path, text=True).strip()
    if origin != url:
        raise SystemExit(f"Unexpected origin for {name}. Use a fresh directory.")
    head = sp.run(
        ["git", "rev-parse", "--verify", "-q", "HEAD"], cwd=path, text=True, stdout=sp.PIPE
    ).stdout.strip()
    if head and head != rev:
        raise SystemExit(f"Different checkout in {path}. Use a fresh directory.")
    # Lake identifies the cloud release of ProofWidgets by its actual Git tag.
    ref = rev
    if name == "proofwidgets":
        tag = package["inputRev"]
        if not re.fullmatch(r"v[0-9.]+", tag):
            raise SystemExit("Unexpected ProofWidgets tag")
        ref = f"refs/tags/{tag}:refs/tags/{tag}"
    if not head:
        call(path, "git", "fetch", "--quiet", "--depth=1", "origin", ref)
        call(path, "git", "checkout", "-q", "--detach", rev)
    print("Pinned", name, rev, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workspace", type=Path, help="new folder for external dependencies")
    p.add_argument("--jobs", type=int, choices=range(1, 7), default=3)
    a = p.parse_args()
    if not __debug__:
        p.error("Python assertions must be enabled.")
    work = a.workspace.resolve()
    if ":" in str(work) or work.is_relative_to(HERE.parent):
        p.error("Use a separate folder outside this package without a colon in its path.")
    if not work.exists():
        work.mkdir(parents=True)
        for name in CONFIGS:
            shutil.copyfile(CONFIG / name, work / name)
    for name in CONFIGS:
        path = work / name
        if not path.is_file() or path.read_bytes() != (CONFIG / name).read_bytes():
            p.error(f"Unexpected contents in {work}. Use a fresh directory.")
    libs = work / ".lake" / "packages"
    libs.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("GIT_TERMINAL_PROMPT", "0")
    os.environ.setdefault("LEAN_NUM_THREADS", str(a.jobs))
    for key in [
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LEAN_SYSROOT",
        "LEAN_PACKAGE",
        "LEAN_PLUGIN_PATH",
        "LEAN_OPTIONS",
        "PYTHONOPTIMIZE",
    ]:
        os.environ.pop(key, None)
    call(work, "lake", "--version")
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        list(pool.map(lambda pkg: fetch(libs, pkg), PACKAGES))
    call(BASE, sys.executable, "-B", "check_sources.py", "--packages", str(libs))
    modules = [
        m for m in (BASE / "external.txt").read_text().splitlines() if m.startswith("Mathlib.")
    ]
    # The general case needs three more library modules, among them Tutte's theorem.
    modules += (HERE / "general" / "external.txt").read_text().split()

    def ready():
        built = libs / "mathlib/.lake/build/lib/lean"
        return all((built / (m.replace(".", "/") + ".olean")).is_file() for m in modules) and all(
            (libs / d["name"] / ".lake/build/lib/lean").is_dir()
            for d in PACKAGES
            if d["name"] != "Cli"
        )

    cache = Path(
        os.environ.get(
            "MATHLIB_CACHE_DIR",
            Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "mathlib",
        )
    )
    if not ready() and cache.is_dir() and next(cache.glob("*.ltar"), None):
        call(work, "lake", "exe", "cache", "unpack")
    if not ready():
        for i in range(4):
            try:
                call(work, "lake", "exe", "cache", "get", *modules)
                break
            except sp.CalledProcessError:
                if i == 3:
                    raise
                print("Retrying missing cache entries…", flush=True)
                time.sleep(2**i)
    if not ready():
        raise SystemExit("Some required library products are missing. Check the Mathlib cache log.")
    check = "\n".join("import " + m for m in modules) + "\n"
    sp.run(["lake", "env", "lean", "--stdin"], cwd=work, input=check, text=True, check=True)
    call(BASE, sys.executable, "-B", "check_sources.py", "--packages", str(libs))
    print("PASS dependencies", libs)


if __name__ == "__main__":
    main()
