"""Cross-check the two Lean face tables, then locate cells in eight exact outputs.

This is an executable consistency check. It does not prove the Python implementation.
"""

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

from bicuboid._core import assemble, shell

HERE = Path(__file__).resolve().parents[1]
EX = HERE / "examples"
CONE = HERE / "lean/bicuboid-formal/formal/Cone"


def face_table(name):
    text = (CONE / name).read_text(encoding="utf-8")
    table = text.split("def face : Face → Quad", 1)[1].split("\n\n", 1)[0]
    rows = re.findall(r"\|\s*(\d+)\s*=>\s*⟨([0-9, ]+)⟩", table)
    assert [int(i) for i, _ in rows] == list(range(10))
    return tuple(tuple(map(int, vs.split(","))) for _, vs in rows)


def canonical(q):
    q = tuple(q)
    return min(t[i:] + t[:i] for t in (q, q[::-1]) for i in range(4))


def face_check():
    original = face_table("Compatibility.lean")
    working = face_table("Shell.lean")
    src = (CONE / "Compatibility.lean").read_text(encoding="utf-8")
    token = src.split("def order : Face ≃ Face where", 1)[1].split("![", 1)[1].split("]", 1)[0]
    order = tuple(map(int, token.split(",")))
    assert sorted(order) == list(range(10))
    assert working == assemble.SPECIAL
    assert tuple(map(canonical, working)) == tuple(canonical(original[i]) for i in order)
    explicit = json.loads((EX / "ten-faces.json").read_text())["faces"]
    for faces in (shell.QUADS, explicit):
        assert Counter(map(canonical, faces)) == Counter(map(canonical, original))
    print("PASS both Lean face tables, the Lean reordering, Python and indexed JSON")
    return {
        "working_face_to_original_face": order,
        "working_faces": working,
        "original_faces": original,
    }


def trace(name, expected, star=False):
    shape = shell.read(EX / name)
    stream, plan = assemble.build(shape, "auto", three=True, star=star)
    v, n = map(int, stream.splitlines()[0].split())
    assert n == expected["cells"] and hashlib.sha256(stream).hexdigest() == expected["sha256"]
    point_order = plan["point_order"]
    assert sorted(point_order) == list(range(12))
    blocks = []
    for i, layer in enumerate(plan["layers"], 1):
        blocks.append(
            dict(
                kind="layer", layer=i, mode=layer["side"], start=layer["start"], stop=layer["stop"]
            )
        )
    if plan["branch"] == "halves":
        assert n == 2 and len(plan["blocks"]) == 2
        blocks = [dict(kind="half", start=i, stop=i + 1) for i in range(2)]
    else:
        for b in plan["blocks"]:
            blocks.append(
                dict(pair=b["pair"] + 1, kind=b["kind"], start=b["start"], stop=b["stop"])
            )
    assert [k for b in blocks for k in range(b["start"], b["stop"])] == list(range(n))
    assert all(b["start"] < b["stop"] for b in blocks)
    parts = Counter()
    for b in blocks:
        parts[b.get("pair", 0)] += b["stop"] - b["start"]
    sums = [parts[0], parts[1] + parts[3], parts[2], parts[4] + parts[5]]
    assert sum(sums) == n
    if name == "asymmetric.json":
        assert sums == [20, 108, 151 if star else 159, 209]
        assert point_order == [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10]
    if star:
        assert [b["kind"] for b in blocks].count("star") == 1
        assert parts[2 if name == "asymmetric.json" else 5] == 151
    print(f"PASS {name:18} {n:3} cells   grouped counts {sums}")
    return dict(
        vertices=v,
        cells=n,
        working_to_input_vertices=point_order,
        groups=sums,
        ranges=blocks,
        sha256=expected["sha256"],
    )


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", type=Path, help="write the report to a new file")
    opts = p.parse_args()
    result = face_check()
    result["convention"] = (
        "Cell ranges [start, stop) are zero-based. Pair numbers start at 1. "
        "Groups are non-pair cells, pairs 1+3, pair 2, pairs 4+5. "
        "examples_bound_488 holds the two meshes that change with --bound 488."
    )
    rows = json.loads((EX / "expected.json").read_text())
    result["examples"] = {name: trace(name, data) for name, data in rows.items()}
    rows = json.loads((EX / "expected488.json").read_text())
    result["examples_bound_488"] = {name: trace(name, data, True) for name, data in rows.items()}
    encoded = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if opts.write:
        with opts.write.open("x", encoding="utf-8") as out:
            out.write(encoded)
    else:
        assert json.loads(encoded) == json.loads((EX / "construction.json").read_text())
        print("PASS complete trace matches examples/construction.json")


if __name__ == "__main__":
    main()
