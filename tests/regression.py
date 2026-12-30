"""Run the 68 ordered boundaries. Each worker checks a single exact output."""

import argparse
import gzip
import hashlib
import json
from concurrent.futures import ProcessPoolExecutor
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from bicuboid import generate

CASES = Path(__file__).parent / "fixtures" / "regression.json"


def check(item):
    key, case = item
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "mesh.hex.gz"
        report = generate(case["vertices"], out)
        digest = hashlib.sha256(gzip.decompress(out.read_bytes())).hexdigest()
        assert digest == report.decompressed_sha256 == case["sha256"], key
        assert report.cells == case["cells"] and report.outer_quads == 10, key
        count = sum(report.contacts_by_shared_vertices.values())
        assert count == comb(report.cells, 2), key
        return key, report.cells, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=2)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Assertions must be enabled.")
    cases = json.loads(CASES.read_text(encoding="utf-8"))
    assert set(cases) == {f"S{i:02d}" for i in range(68)}
    # Large rational coordinates dominate the running time. Schedule them first.
    order = sorted(cases.items(), key=lambda item: len(str(item[1]["vertices"])), reverse=True)
    cells = pairs = 0
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for i, (key, n, count) in enumerate(pool.map(check, order), 1):
            cells += n
            pairs += count
            print(
                f"[{i:2}/{len(cases)}] {key}  {n:3} cells  {count:6} pairs  SHA-256 OK", flush=True
            )
    assert (cells, pairs) == (30_516, 7_347_937)
    print(f"PASS {len(cases)} inputs, {cells:,} cells, {pairs:,} pairs")


if __name__ == "__main__":
    main()
