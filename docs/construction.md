# From the boundary to 496 cells

[Home](../README.md) · [Input](../examples/asymmetric.json) · [Exact cell ranges](../examples/construction.json) · [Theorem](../lean/statement/BoundaryInput.lean#L442)

Start with the asymmetric input. The heights of its waist vertices alternate between ½ and −½. An ordinary split into two cells would require a planar face through all four vertices. The constructive proof instead builds interfaces inside the solid while leaving its ten exterior quadrilaterals intact.

## 1. Recognize the boundary

The two caps and the four-cycles around the waist determine the connectivity. For an explicit face list, [shell.labels](../bicuboid/_core/shell.py#L55) recognizes the four waist vertices by their degree. It recovers the two caps and the four chains between them. The input checker verifies the cyclic order, planar strict convexity, proper contacts and a nonzero enclosed volume. The [assembler](../bicuboid/_core/assemble.py#L262) also checks convex support planes.

Lean uses one face order for the [input](../lean/bicuboid-formal/formal/Cone/Compatibility.lean#L69) and a second for the [construction](../lean/bicuboid-formal/formal/Cone/Shell.lean#L20). In the latter order, faces form five adjacent pairs. The first edge of each face is the shared edge of that pair. The Python implementation uses the same paired ordering in `assemble.SPECIAL`.

Three index sets occur in the example. The **input vertices** are the twelve labels in the file. The **working vertices** are a permutation of those labels, here `[3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10]`. The **mesh vertices** include interior points and have their own indices. Compare positions using exact coordinates.

## 2. Agree on a shared edge

Two neighboring quadrilaterals can use different projective coordinates on the same edge. In each quadrilateral, the intersection of the diagonals determines positive homogeneous weights. Normalize the weight of the first shared endpoint to 1 and denote the weight of the second by *b*.

In these coordinates, the point halfway along the reference edge lands at fraction `b / (1 + b)` of the physical edge. A weight of 1 places that point at ½, and a weight of 2 places it at ⅔. A projection that identifies the two reference edges needs those positions to agree. Comparing this one interior mark is enough to test agreement of the edge parameters.

See [ratios](../bicuboid/_core/assemble.py#L28), [common_point_iff](../lean/bicuboid-formal/formal/Reading.lean#L47) and [one_tick_iff](../lean/bicuboid-formal/formal/Reading.lean#L95). The [weight schedule](../bicuboid/_core/assemble.py#L85) is computed before assembling cells.

The placement of an inner boundary can change these weights. On this example, [mantle.choose](../bicuboid/_core/mantle.py#L171) selects two layers of ten cells. They keep the input boundary fixed while preparing three pairs for direct projections. Each layer serves a geometric constraint, so uniform scaling alone would not suffice. The [two-layer proof](../lean/bicuboid-formal/formal/Cone/TriMesh.lean#L63) handles the corresponding branch.

## 3. Share projections between regions

A direct construction costs 58 cells per compatible pair. A more general arrangement uses one extra cell and three 58-cell constructions, for 175 in all. Treating the five pairs separately after the two layers would give `20 + 3 × 58 + 2 × 175 = 544`.

Across selected interfaces, neighboring sweeps can be designed together. This replaces two independently built strips with a compatible arrangement, saving eight cells per interface. An arbitrary pair of adjacent hexahedra need not have a hexahedral union. The proof checks the placement constraints and the result of the joint construction before counting those savings.

The following ranges apply to the default [asymmetric input](../examples/asymmetric.json). Cell indices start at zero. Each interval includes the left endpoint and excludes the right. Pair numbers start at one.

| Region | Cell slices | Count | Python | Lean |
| --- | --- | ---: | --- | --- |
| Outer layers | `[0:10]`, `[10:20]` | 20 | [mantle](../bicuboid/_core/mantle.py) | [triOpen](../lean/bicuboid-formal/formal/Cone/TriMesh.lean#L63) |
| Pairs 1 and 3 | `[20:74]`, `[233:287]` | 2 × 58 − 8 = 108 | [union](../bicuboid/_core/union.py#L28) | [merged](../lean/bicuboid-formal/formal/Cone/TwinSweep.lean#L45) |
| Pair 2 | `[74:233]` | 175 − 16 = 159 | [focus](../bicuboid/_core/focus.py#L119) | [paired_tight](../lean/bicuboid-formal/formal/Cone/Tight.lean#L12) |
| Pairs 4 and 5 | `[287:337]`, `[337:496]` | 58 + 175 − 24 = 209 | [trident](../bicuboid/_core/trident.py#L161) | [tridentJoin](../lean/bicuboid-formal/formal/Cone/TriJoin.lean#L47) |

The core has **476 cells**. [triCore](../lean/bicuboid-formal/formal/Cone/TriMesh.lean#L42) combines its three regions under the same placement assumptions and verifies their exterior trace. Together with the two outer layers, this gives **496**. [Paper.counts](../lean/bicuboid-formal/formal/Reading.lean#L229) collects the arithmetic.

The implementation uses other branches when possible. A planar waist with both caps separated from it permits a direct two-cell split. When a cap and its four neighboring faces are coplanar, a [separate construction](../lean/bicuboid-formal/formal/Cone/CrownBound.lean#L14) gives at most 490 cells. The full case analysis is in [TriBound.lean](../lean/bicuboid-formal/formal/Cone/TriBound.lean#L23).

Run `python3.12 -m tests.trace` from the repository root. It compares the face tables, the permutations and the exact mesh hashes, then checks every cell range against [construction.json](../examples/construction.json). Use `--write new-trace.json` to save a fresh trace.

## Reading an output file

`read_mesh` accepts plain `.hex` and gzip-compressed `.hex.gz` files. After decompression, the first line is `V H`. Then come `V` homogeneous integer rows `x y z w` and `H` cell rows. The weight `w` is positive. The writer reduces each homogeneous quadruple by its greatest common divisor.

A row `a b c d e f g h` gives cycles `a b c d` and `e f g h` with connecting edges `a–e`, `b–f`, `c–g` and `d–h`. The order corresponds to reference corners `000 100 110 010 001 101 111 011`. All vertex references start at zero.

To recover the 176 cells in the illustration, run this from the repository root.

```python
from bicuboid import read_mesh

vertices, cells = read_mesh("examples/expanded.hex.gz")
height = [x - 2 * y + z - 1 for x, y, z in vertices]
cut = [
    j
    for j, cell in enumerate(cells)
    if min(height[i] for i in cell) < 0 < max(height[i] for i in cell)
]
assert len(cut) == 176
```

## What the checks establish

- [closed.py](../bicuboid/_core/closed.py) reconstructs the cells from physical-coordinate formulas and compares their faces against the template-based result. This check runs during generation.
- [verify.py](../bicuboid/_core/verify.py) checks the supporting planes, convex cell faces, orientations, incidence and edge and vertex links. It matches the prescribed exterior faces exactly.
- [pairs.py](../bicuboid/_core/pairs.py) uses integer projection bounds to separate groups of disjoint cells and checks the remaining pairs by clipping. The report groups pairs by 0, 1, 2 or 4 common vertices.
- [quality.py](../bicuboid/_core/quality.py) tests all 27 tensor-product Bernstein coefficients of each trilinear Jacobian determinant. Strict positivity is sufficient on the closed reference cube. An inconclusive certificate alone cannot establish inversion. The minimum corner scaled Jacobian is a separate rounded diagnostic.
- The SHA-256 digest covers the **decompressed** ASCII mesh. Gzip implementation differences leave this comparison unaffected.

The [Lean theorem](../lean/statement/BoundaryInput.lean#L442) concerns every input satisfying its geometric hypotheses. The executable comparisons are finite tests of this implementation.
