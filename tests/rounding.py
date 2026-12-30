"""Reproduce the binary64 *corner* experiment for the 68 adaptive meshes.

The exact mesh is hash checked first. Each Cartesian coordinate is rounded
once, then represented by its exact binary rational value. All determinant
signs below use integers. Positive corners alone do not certify a whole cell.
"""

import csv
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import product

from bicuboid._core import assemble, quality, shell
from bicuboid._core.linear import cross, dot, sub

from .regression import CASES


def signs(vertices, cells):
    # Clear denominators with one common positive power of two.
    rounded = [tuple(float(Fraction(a, v[3])).as_integer_ratio() for a in v[:3]) for v in vertices]
    scale = max(d for pt in rounded for _, d in pt)
    points = [tuple(n * (scale // d) for n, d in pt) for pt in rounded]
    # Follow the edges at a corner in reference-coordinate order.
    adj = {
        b: tuple(quality.BITS.index(b[:i] + (1 - b[i],) + b[i + 1 :]) for i in range(3))
        for b in product((0, 1), repeat=3)
    }
    totals = Counter()
    affected = 0
    for cell in cells:
        bad = False
        for i, b in enumerate(quality.BITS):
            corner = points[cell[i]]
            x, y, z = (sub(points[cell[j]], corner) for j in adj[b])
            det = dot(cross(x, y), z) * (-1) ** sum(b)
            totals[(det > 0) - (det < 0)] += 1
            bad |= det <= 0
        affected += bad
    return affected, totals[-1], totals[0], totals[1]


def main():
    if not __debug__ or sys.float_info.mant_dig != 53:
        raise SystemExit("Use binary64 Python floats and enable assertions.")
    cases = json.loads(CASES.read_text(encoding="utf-8"))
    with CASES.with_name("binary64.csv").open(encoding="ascii", newline="") as stream:
        expected = {key: tuple(map(int, counts)) for key, *counts in list(csv.reader(stream))[1:]}
    assert cases.keys() == expected.keys() and len(cases) == 68
    count = cells = 0
    for key, case in cases.items():
        data, _ = assemble.build(shell.parse(case["vertices"]), "auto", three=True)
        assert hashlib.sha256(data).hexdigest() == case["sha256"], key
        result = signs(*quality.read(data))
        assert result == expected[key], (key, result, expected[key])
        count += result[0] > 0
        cells += result[0]
        if result[0]:
            print(key, result[0], "cells with nonpositive corners", flush=True)
    assert (count, cells) == (18, 2272)
    print(f"PASS {count}/{len(cases)} affected meshes, {cells:,} cells with nonpositive corners")


if __name__ == "__main__":
    main()
