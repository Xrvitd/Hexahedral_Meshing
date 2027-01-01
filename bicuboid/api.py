"""Public interface. All geometric decisions use integers or rational numbers."""

from __future__ import annotations

import gzip
import hashlib
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import TypeAlias

from ._core import assemble, closed, pairs, quality, shell, verify

Boundary: TypeAlias = str | Path | dict | list | tuple
Point: TypeAlias = tuple[Fraction, Fraction, Fraction]


@dataclass(frozen=True)
class MeshReport:
    """Summary of a checked mesh. Indices in the mesh file are zero-based."""

    vertices: int
    cells: int
    outer_quads: int
    interior_quads: int
    contacts_by_shared_vertices: dict[int, int]
    min_corner_scaled_jacobian: float
    decompressed_sha256: str


def _boundary(source: Boundary) -> shell.Shell:
    if not __debug__:
        raise RuntimeError("The geometry checks require assertions. Remove -O and -OO.")
    return shell.read(source)


def _bytes(path: str | Path) -> bytes:
    path = Path(path)
    if path.suffix == ".gz":
        with gzip.open(path, "rb") as f:
            return f.read()
    return path.read_bytes()


def read_mesh(path: str | Path) -> tuple[list[Point], list[tuple[int, ...]]]:
    """Read a .hex or .hex.gz file into exact Cartesian points and cell indices.

    Checks syntax and indexing. Use verify_mesh for the full geometry checks.
    """
    vertices, cells = quality.read(_bytes(path))
    return [(Fraction(x, w), Fraction(y, w), Fraction(z, w)) for x, y, z, w in vertices], cells


def _check(shape: shell.Shell, data: bytes) -> MeshReport:
    # Read once from disk. The independent checks see the same byte stream.
    vertices, cells = quality.read(data)
    try:
        walls = verify.verify(data, shape)
        contacts = pairs.check(data)
        n = len(cells)
        assert walls["vertices"] == len(vertices)
        assert walls["cells"] == n
        assert walls["exterior_quads"] == 10
        assert walls["interior_quads"] == 3 * n - 5
        assert sum(contacts.values()) == n * (n - 1) // 2
    except AssertionError as error:
        detail = str(error) or "failed an incidence or support-plane test"
        raise ValueError(f"Invalid mesh for the given boundary. {detail}") from error
    score = quality.check(vertices, cells)
    return MeshReport(
        vertices=len(vertices),
        cells=n,
        outer_quads=walls["exterior_quads"],
        interior_quads=walls["interior_quads"],
        contacts_by_shared_vertices=dict(sorted(contacts.items())),
        min_corner_scaled_jacobian=score,
        decompressed_sha256=hashlib.sha256(data).hexdigest(),
    )


def verify_mesh(boundary: Boundary, path: str | Path) -> MeshReport:
    """Recheck the geometry against a boundary without rerunning the mesher.

    The Bernstein test is sufficient. Failure to obtain that certificate alone
    does not establish that an arbitrary supplied mesh is inverted.
    """
    return _check(_boundary(boundary), _bytes(path))


def generate(boundary: Boundary, output: str | Path, *, bound: int = 496) -> MeshReport:
    """Construct at most 496 cells and write a new .hex.gz after all checks.

    With bound=488, a star block replaces one block wherever the default needs 490
    or 496 cells. The result has at most 482 or 488 cells. They are usually much thinner.
    All other inputs give the same mesh for both bounds.

    Pass a JSON path, twelve ordered coordinate triples, or a dictionary of
    vertices and faces. Python floats are rejected. Use integers, Fraction
    objects or rational strings for in-memory input.
    """
    output = Path(output)
    if not output.name.endswith(".hex.gz"):
        raise ValueError("Choose an output filename ending in .hex.gz.")
    if output.exists():
        raise FileExistsError(f"Refusing to overwrite {output}. Choose a new output file.")
    if bound not in (488, 496):
        raise ValueError("Choose 496 or 488 as the bound.")
    shape = _boundary(boundary)
    data, plan = assemble.build(shape, "auto", three=True, star=bound == 488)
    if plan.get("star") is None:
        # Cross-check the template evaluation with the physical-coordinate formulas.
        # They do not cover the star block, whose mesh relies on _check alone.
        closed.check(
            shape.labelled,
            assemble.schedule,
            data,
            mode="halves" if plan["branch"] == "halves" else "adaptive",
            mask=plan["mask"],
            sides=[layer["side"] for layer in plan["layers"]],
            permutation=plan["permutation"],
            pairs=plan["pairs"],
        )
    report = _check(shape, data)
    assert 0 < report.cells <= bound
    assemble.save(data, output)  # Uses exclusive creation even if another writer won the race.
    return report
