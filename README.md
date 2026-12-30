# Every Convex Bicuboid Admits a Geometric Hex Mesh

[Paper (PDF)](HexahedronMeshProofPaper.pdf) · [中文说明](README.zh-CN.md) · [Construction guide](docs/construction.md) · [Lean theorem](lean/statement/BoundaryInput.lean#L442) · [Proof replay](lean/README.md)

Code and formal proof for the [manuscript](HexahedronMeshProofPaper.pdf) by **Hongyang Lin** and **Rui Xu**. [Citation metadata](CITATION.cff)

**Can ten prescribed quadrilaterals enclose a mesh of convex hexahedra without splitting a single boundary face?** For a convex bicuboid, the answer is yes. This repository contains an exact Python construction and a Lean 4 proof that **at most 496 cells** suffice.

![A bicuboid with a nonplanar waist, a saddle spanning the waist, and a planar cut through the hexahedral mesh](docs/waist.png)

A bicuboid has the boundary connectivity of two cubes glued along a face. When its four waist vertices move out of plane, the obvious two-cell mesh breaks down. The saddle in the middle illustrates the obstruction. Every face in the final mesh is planar. At right, the plane `x − 2y + z = 1` cuts 176 cells in the [expanded example](examples/expanded.hex.gz), which uses the same boundary as the default example and a different interior placement.

## Try it

From the repository root, use **Python 3.12** with assertions enabled. The mesher uses only the standard library. No installation is needed.

```sh
python3.12 -m bicuboid examples/ten-faces.json two.hex.gz
python3.12 -m bicuboid examples/asymmetric.json result.hex.gz
python3.12 -m bicuboid --verify examples/asymmetric.json result.hex.gz
```

| Input | What changes at the waist | Vertices in the mesh | Cells | Intact boundary quads |
| --- | --- | ---: | ---: | ---: |
| [Prism](examples/ten-faces.json) | All four vertices lie in one plane | 12 | 2 | 10 |
| [Asymmetric bicuboid](examples/asymmetric.json) | The heights alternate between +½ and −½ | 528 | 496 | 10 |

Generation checks the entire mesh before creating the output file. Choose a new filename on each run. The last command reads the saved mesh and repeats the geometric checks independently of construction. To check the cutaway shown above, substitute `examples/expanded.hex.gz` for `result.hex.gz` in the last command.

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

For use outside this checkout, `python3.12 -m pip install .` installs the package and the `bicuboid` command. The [API](bicuboid/api.py) also accepts an in-memory list of points or a dictionary with vertices and faces.

### Supply your own boundary

The solid must be compact, convex and three-dimensional. Its ten faces must be planar, strictly convex quadrilaterals that meet exactly along their prescribed edges and vertices. Adjacent faces may be coplanar.

- **Ordered points** — follow [asymmetric.json](examples/asymmetric.json). List the four corners of one cap, the four waist vertices, then the other cap. Each ring uses the same cyclic order. Vertices `i`, `i+4`, `i+8` form a chain for each `i` in 0–3.
- **Explicit faces** — follow [ten-faces.json](examples/ten-faces.json). Use twelve `vertices` and ten zero-based `faces`. List each face cyclically in either direction. Vertex labels and the order of faces may vary.
- Use integers, finite JSON decimals or strings such as `"54/41"`. In Python, use integers, strings or `fractions.Fraction`. Rounding the input can destroy exact planarity.

The output is gzip-compressed ASCII. The first line holds the vertex and cell counts. Each vertex row `x y z w` denotes the point `(x/w, y/w, z/w)` with positive `w`. Each cell lists two corresponding four-cycles of zero-based vertex indices. [File conventions and checks](docs/construction.md#reading-an-output-file) explain the ordering and the reported statistics.

## Inspect the proof

[**paper496**](lean/statement/BoundaryInput.lean#L442) states the result over real coordinates. The cells cover the input, have disjoint interiors and meet along whole common faces, edges or vertices. Each prescribed quadrilateral survives as a single cell face. No new vertex lies on the boundary. Each trilinear cell map is a homeomorphism with nonvanishing Jacobian determinant throughout the closed reference cube.

To rebuild from source on macOS or Linux, install Git, Bash and Elan. The first run downloads Lean and the pinned dependencies. Start with fresh directories outside the checkout.

```sh
elan toolchain install leanprover/lean4:v4.24.0
python3.12 lean/prepare.py ../lean-deps
python3.12 lean/prove.py --packages ../lean-deps/.lake/packages --work ../lean-run --jobs 3
```

A full replay finishes with `PASS paperBounds and paper496`. See the [Lean guide](lean/README.md) for cached builds, axiom checks, replay coverage and the trusted dependencies.

## Reproduce the examples

| Command | Check |
| --- | --- |
| `python3.12 -m unittest discover -v` | Six construction paths, the illustrated cut, invalid inputs, corrupted meshes and the CLI |
| `python3.12 -m tests.trace` | Both Lean face tables, the Python ordering and the exact cell ranges in [six meshes](examples/construction.json) |
| `python3.12 -m tests.rounding` | Binary64 corner signs after one rounding, compared with the [per-input counts](tests/fixtures/binary64.csv) |
| `python3.12 -m tests.regression --jobs 3` | All 68 ordered inputs, 30,516 cells, 7,347,937 unordered cell pairs and the reference mesh hashes |

The [construction guide](docs/construction.md) follows one mesh from the ten faces to the final count of `20 + 108 + 159 + 209 = 496`.

## Scope and numerical use

Theorem 3.1 covers convex solids with the specified bicuboid boundary. The general question for quadrangulated three-balls remains outside its scope. The bound of 496 comes with no claim of minimality or uniform shape quality. The Lean theorem proves the real-coordinate construction. The Python implementation is tested separately, including a second coordinate calculation and exact intersection checks.

**Keep the rational coordinates for verification.** The default construction can produce very thin cells. In the paired precision experiment, rounding the adaptive outputs to binary64 produced at least one nonpositive corner determinant in 18 of 68 meshes. Positive corners alone cannot certify a complete cell. Revalidate any converted mesh before numerical use.

## License

The Python code, Lean proofs and verification scripts are released under the [MIT License](LICENSE). The manuscript and its figures are excluded from this software license. Lean, Mathlib and other external dependencies retain their own licenses.
