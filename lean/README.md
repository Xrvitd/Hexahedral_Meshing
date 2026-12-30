# Checking the 496-cell theorem in Lean

[Project](../README.md) · [Theorem and hypotheses](statement/BoundaryInput.lean#L442) · [Why the hypotheses suffice](statement/README.md) · [Core audit](bicuboid-formal/README.md)

The proof is independent of the Python mesher. A Python driver coordinates compilation and compares reports. Lean checks the mathematical declarations.

## Read the statement

The namespace is `HexMesh.Cone.Shell.Original.Boundary`. Start with the following definitions and theorems.

| Source | Meaning |
| --- | --- |
| [Covers, Contacts, Crosses](statement/BoundaryInput.lean#L204) | Ten quadrilaterals cover the boundary of a compact convex solid with nonempty interior. Each intersection is exactly the convex hull of its shared labels. Each face's open diagonals meet. |
| [hypotheses](statement/BoundaryInput.lean#L421) | These boundary tests imply the geometric preconditions used internally. |
| [paperBounds](statement/BoundaryInput.lean#L430) | The same input admits an 875-cell mesh, a mesh with at most 544 cells and one with at most 496. These may have different interior vertices. |
| [paper496](statement/BoundaryInput.lean#L442) | The 496-cell conclusion, with the boundary and cell-map guarantees spelled out. |
| [Mesh](bicuboid-formal/formal/Cone/Mesh.lean#L7) | Coverage, solid convex cells, cube face lattices, disjoint interiors and whole-face contacts. |
| [RegularQ1](bicuboid-formal/formal/Cone/ElementMap.lean#L39) and [HomeomorphicQ1](bicuboid-formal/formal/Cone/PhysicalMap.lean#L27) | The trilinear map is a homeomorphism onto the cell. Its determinant has a constant strict sign on the closed reference cube, with sign depending on the corner ordering. |

To follow the bound backward, read [common_bounds](bicuboid-formal/formal/Bridge.lean#L70), [trident_intact](bicuboid-formal/formal/Cone/TriBound.lean#L40) and [triCore](bicuboid-formal/formal/Cone/TriMesh.lean#L42). The [construction guide](../docs/construction.md) traces the cell counts through the executable implementation.

## Build from a fresh checkout

Run these commands from the **repository root**, with Python 3.12, Git, Bash and Elan on macOS or Linux. Use paths without colons. Reserve several GB outside the repository for dependencies and build products.

```sh
elan toolchain install leanprover/lean4:v4.24.0
python3.12 lean/prepare.py ../lean-deps
python3.12 lean/prove.py --packages ../lean-deps/.lake/packages --work ../lean-run --jobs 3
```

[prepare.py](prepare.py) reads the [Lake lockfile](bicuboid-formal/formal/lake-manifest.json), fetches nine pinned package revisions and gets the required Mathlib build products. It can reuse a local Mathlib cache. Repeat that command to resume an interrupted download. With a matching dependency tree already provisioned, skip preparation and pass its absolute `.lake/packages` path to [prove.py](prove.py).

Use a **new** work directory for each clean build. The build runner first checks the original source inventory, then constructs all 422 modules in a separate directory, audits logical dependencies and runs kernel replay. The [statement checker](statement/check.sh) compiles the last module, checks ten axiom reports and replays all 423 modules. A default Lake build alone omits some of these entries.

The last lines should include

```text
Verified the extended replay.
PASS paperBounds and paper496
```

Follow compilation in `../lean-run/bicuboid-formal/rebuild.log` and the first kernel replay in `../lean-run/bicuboid-formal/build/kernel.log`. The extended replay is printed to the terminal. For a second check of the theorem against a completed core build, reuse the same work directory and pass `--statement-only`. This repeats the extended replay.

## Audit coverage

The 422-module [core](bicuboid-formal/) is preserved byte for byte, including its two inventories and the recorded evidence used by its verifier. [BoundaryInput.lean](statement/BoundaryInput.lean) adds the statement in terms of the ten input faces. All 423 sources are checked by the commands above. No project object files are shipped.

The combined replay checks 11,301 distinct local declarations, including 8,668 theorem declarations. It matches 16 duplicate equation theorems against prior copies. The replay omits six compiler-generated recursion helpers. The audit finds zero references to them in the checked proof graph. The core audit and theorem reports allow only `propext`, `Classical.choice` and `Quot.sound`. This verification trusts the Lean 4.24.0 kernel and the pinned external libraries. See [ReplayProof.lean](bicuboid-formal/ReplayProof.lean) for the replay implementation.

For a fast check of the core inventory and **previously recorded** logs, run the following commands. This step does not compile or replay the proof.

```sh
(cd lean/bicuboid-formal && python3.12 -B check_sources.py && python3.12 -B validate.py --recorded)
```
