# TOPP 27 · A proof for convex bicuboids

[Project website](https://hexahedralmesh.com) · [Paper (PDF)](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf) · [中文说明](README.zh-CN.md) · [Lean theorem](lean/bound488/S488/Bound.lean#L62) · [Construction guide](docs/construction.md) · [BibTeX](#citation)

**We prove the convex bicuboid case of [TOPP 27, Hexahedral Meshing](https://topp.openproblem.net/p27).** Every convex bicuboid can be partitioned into at most **488 convex hexahedra** with planar faces. All ten boundary quadrilaterals remain intact.

[Every Convex Bicuboid Admits a Geometric Hex Mesh](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf) by **Hongyang Lin** and **Rui Xu**. This repository includes the [Lean 4 proof](lean/README.md) of Theorem 3.1 and an [exact Python construction](bicuboid/api.py).

The paper also treats general solids. A strictly star-shaped solid with an even number `F` of boundary quads has a mesh with exactly `385F/2` cells. A solid of any topology with strictly convex boundary quads has a mesh exactly when `F` is even and every mod-2 cycle of boundary edges that bounds in the solid has even length. [Zheng Yu's concurrent PolyHex project](https://github.com/lililii124/PolyHex-/tree/087a778b77e2c7400285c19f48dfbf3810f86081) proves the same criterion by a different construction, with a complete Lean formalization. Our Lean proof covers the bicuboid bound, the star-shaped case for supplied surface data and the final gluing step. The [general-case guide](lean/general/README.md) says what is not formalized.

![A bicuboid with a nonplanar waist, a saddle spanning the waist, and a planar cut through the hexahedral mesh](docs/waist.png)

A bicuboid has the boundary connectivity of two cubes glued along a face. When its four waist vertices move out of plane, the obvious two-cell mesh breaks down. The saddle in the middle illustrates the obstruction. Every face in the final mesh is planar. At right, the plane `x − 2y + z = 1` cuts 176 cells in the [expanded example](examples/expanded.hex.gz), which uses the same boundary as the default example and a different interior placement.

## How this fits into TOPP 27

[The Open Problems Project, Problem 27](https://topp.openproblem.net/p27) asks whether every simply connected polyhedron with an even number of boundary quads can be filled with hexahedra that respect those quads. For strictly convex planar boundary quads the answer is yes. [Yu](https://github.com/lililii124/PolyHex-/tree/087a778b77e2c7400285c19f48dfbf3810f86081) proved this in December 2026, and the problem page records that proof.

Why focus on ten faces? In the [reduction by Bern, Eppstein and Erickson](https://arxiv.org/pdf/cs/0108020#page=10), removing a warped interface between two neighboring pieces leaves five planar quads on each side. Their Open Problem 2 asks whether every such warped bicuboid admits a geometric mesh. Our theorem answers this question for **convex bicuboids**, including those with a nonplanar waist. The general case in our paper does not use this reduction. It cuts the solid into convex cells directly.

## Try it

From the repository root, use **Python 3.12** with assertions enabled. The mesher uses only the standard library. No installation is needed.

```sh
python3.12 -m bicuboid examples/ten-faces.json two.hex.gz
python3.12 -m bicuboid examples/asymmetric.json result.hex.gz
python3.12 -m bicuboid --verify examples/asymmetric.json result.hex.gz
python3.12 -m bicuboid --bound 488 examples/asymmetric.json smaller.hex.gz
```

| Input | What changes at the waist | Vertices in the mesh | Cells | Intact boundary quads |
| --- | --- | ---: | ---: | ---: |
| [Prism](examples/ten-faces.json) | All four vertices lie in one plane | 12 | 2 | 10 |
| [Asymmetric bicuboid](examples/asymmetric.json) | The heights alternate between +½ and −½ | 528 | 496 | 10 |
| The same with `--bound 488` | | 520 | 488 | 10 |
| The [boundary published with PolyHex](examples/polyhex-axis.json), with `--bound 488` | The heights alternate between +1 and −1 | 520 | 488 | 10 |

**The default construction needs up to 496 cells because its cells are usually better shaped.** With `--bound 488` the count drops to the proven bound. On all 45 test inputs that go from 496 to 488 cells, the thinnest cell gets much thinner. On the 12 inputs that go from 490 to 482 cells, it gets better in six cases and worse in six. Inputs that need fewer than 490 cells give the same mesh either way.

Generation checks the entire mesh before creating the output file. Choose a new filename on each run. The third command reads the saved mesh and repeats the geometric checks independently of construction. To check the cutaway shown above, substitute `examples/expanded.hex.gz` for `result.hex.gz` in that command.

### Use the Python API

```python
from bicuboid import generate, read_mesh, verify_mesh

source = "examples/asymmetric.json"
report = generate(source, "my-mesh.hex.gz")
points, cells = read_mesh("my-mesh.hex.gz")
assert (len(points), len(cells), report.outer_quads) == (528, 496, 10)
first_cell = [points[i] for i in cells[0]]  # Exact Fraction coordinates
assert verify_mesh(source, "my-mesh.hex.gz") == report
```

For use outside this checkout, `python3.12 -m pip install .` installs the package and the `bicuboid` command. The [API](bicuboid/api.py) also accepts an in-memory list of points or a dictionary with vertices and faces. Pass `bound=488` to `generate` for the smaller count.

### Supply your own boundary

The solid must be compact, convex and three-dimensional. Its ten faces must be planar, strictly convex quadrilaterals that meet exactly along their prescribed edges and vertices. Adjacent faces may be coplanar.

- **Ordered points** — follow [asymmetric.json](examples/asymmetric.json). List the four corners of one cap, the four waist vertices, then the other cap. Each ring uses the same cyclic order. Vertices `i`, `i+4`, `i+8` form a chain for each `i` in 0–3.
- **Explicit faces** — follow [ten-faces.json](examples/ten-faces.json). Use twelve `vertices` and ten zero-based `faces`. List each face cyclically in either direction. Vertex labels and the order of faces may vary.
- Use integers, finite JSON decimals or strings such as `"54/41"`. In Python, use integers, strings or `fractions.Fraction`. Rounding the input can destroy exact planarity.

The output is gzip-compressed ASCII. The first line holds the vertex and cell counts. Each vertex row `x y z w` denotes the point `(x/w, y/w, z/w)` with positive `w`. Each cell lists two corresponding four-cycles of zero-based vertex indices. [File conventions and checks](docs/construction.md#reading-an-output-file) explain the ordering and the reported statistics.

## Inspect the proof

[**paper488**](lean/bound488/S488/Bound.lean#L62) states the result over real coordinates. It is the first claim of Theorem 3.1 in the paper. [paper496](lean/statement/BoundaryInput.lean#L442) is the same statement with the earlier bound of 496. The cells cover the input, have disjoint interiors and meet along whole common faces, edges or vertices. Each prescribed quadrilateral survives as a single cell face. No new vertex lies on the boundary. Each trilinear cell map is a homeomorphism with nonvanishing Jacobian determinant throughout the closed reference cube.

To rebuild from source on macOS or Linux, install Git, Bash and Elan. The first run downloads Lean and the pinned dependencies. Start with fresh directories outside the checkout.

```sh
elan toolchain install leanprover/lean4:v4.24.0
python3.12 lean/prepare.py ../lean-deps
python3.12 lean/prove.py --packages ../lean-deps/.lake/packages --work ../lean-run --jobs 3
```

A full replay finishes with `PASS paperBounds, paper496, paper488 and paper482`. The last theorem gives 482 cells if one end lies in one plane with its four neighbors. The run then checks the general case and ends with `PASS the general case`. See the [Lean guide](lean/README.md) for cached builds, axiom checks, replay coverage and the trusted dependencies.

## Reproduce the examples

| Command | Check |
| --- | --- |
| `python3.12 -m unittest discover -v` | Six construction paths, both star blocks, the illustrated cut, invalid inputs, corrupted meshes and the CLI |
| `python3.12 -m tests.trace` | Both Lean face tables, the Python ordering and the exact cell ranges in [eight meshes](examples/construction.json) |
| `python3.12 -m tests.rounding` | Binary64 corner signs after one rounding, compared with the [per-input counts](tests/fixtures/binary64.csv) |
| `python3.12 -m tests.regression --jobs 3` | All 68 ordered inputs, 30,516 cells, 7,347,937 unordered cell pairs and the reference mesh hashes |
| `python3.12 -m tests.regression --bound 488 --jobs 3` | The same inputs with the smaller bound, 30,060 cells and 7,124,389 pairs |

The [construction guide](docs/construction.md) follows one mesh from the ten faces to the count of `20 + 108 + 159 + 209 = 496`, and then to `20 + 108 + 151 + 209 = 488`.

## Scope and numerical use

The bound of 488 comes with no claim of minimality or uniform shape quality. The Lean theorem proves the real-coordinate construction. The Python implementation is tested separately, including a second coordinate calculation and exact intersection checks.

**Keep the rational coordinates for verification.** The default construction can produce very thin cells. In the paired precision experiment, rounding the adaptive outputs to binary64 produced at least one nonpositive corner determinant in 18 of 68 meshes. With `--bound 488` it is 24 of 68. Positive corners alone cannot certify a complete cell. Revalidate any converted mesh before numerical use.

## License

The Python code, Lean proofs and verification scripts are released under the [MIT License](LICENSE). The manuscript and its figures are excluded from this software license. Lean, Mathlib and other external dependencies retain their own licenses.

## Citation

If you use the construction or the formal proof, please cite the [manuscript](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf). A machine-readable entry is available in [CITATION.cff](CITATION.cff).

```bibtex
@unpublished{lin2026bicuboid,
  author = {Lin, Hongyang and Xu, Rui},
  title  = {{Every Convex Bicuboid Admits a Geometric Hex Mesh}},
  year   = {2026},
  note   = {Manuscript},
  url    = {https://hexahedralmesh.com}
}
```
