# Checking the cell bounds in Lean

[Project](../README.md) · [Theorem with 488 cells](bound488/S488/Bound.lean#L62) · [Theorem with 496 cells and hypotheses](statement/BoundaryInput.lean#L442) · [Why the hypotheses suffice](statement/README.md) · [What changes for 488](bound488/README.md) · [Core audit](bicuboid-formal/README.md) · [General case](general/README.md)

The proof is independent of the Python mesher. A Python driver coordinates compilation and compares reports. Lean checks the mathematical declarations.

## Read the statement

The namespace is `HexMesh.Cone.Shell.Original.Boundary`. Start with the following definitions and theorems.

| Source | Meaning |
| --- | --- |
| [Covers, Contacts, Crosses](statement/BoundaryInput.lean#L204) | Ten quadrilaterals cover the boundary of a compact convex solid with nonempty interior. Each intersection is exactly the convex hull of its shared labels. Each face's open diagonals meet. |
| [hypotheses](statement/BoundaryInput.lean#L421) | These boundary tests imply the geometric preconditions used internally. |
| [paperBounds](statement/BoundaryInput.lean#L430) | The same input admits an 875-cell mesh, a mesh with at most 544 cells and one with at most 496. These may have different interior vertices. |
| [paper496](statement/BoundaryInput.lean#L442) | The 496-cell conclusion, with the boundary and cell-map guarantees spelled out. |
| [paper488](bound488/S488/Bound.lean#L62) | The statement of `paper496` with at most 488 cells. |
| [paper482](bound488/S488/Bound.lean#L75) | At most 482 cells if one end lies in one plane with its four neighbors. |
| [Mesh](bicuboid-formal/formal/Cone/Mesh.lean#L7) | Coverage, solid convex cells, cube face lattices, disjoint interiors and whole-face contacts. |
| [RegularQ1](bicuboid-formal/formal/Cone/ElementMap.lean#L39) and [HomeomorphicQ1](bicuboid-formal/formal/Cone/PhysicalMap.lean#L27) | The trilinear map is a homeomorphism onto the cell. Its determinant has a constant strict sign on the closed reference cube, with sign depending on the corner ordering. |

The general case has its own namespace, `HexMesh.Cone.General`, and its own [guide](general/README.md).

| Source | Meaning |
| --- | --- |
| [Sheet.free](general/General/FreePair.lean) | Two pyramids on a common radial triangle, with arbitrary base shapes and weights, are filled by 385 cells. |
| [Surface.Star.meshView](general/General/Star.lean) | A star-shaped solid, convex or not, whose boundary is an oriented two-coloured surface of `2n` quadrilaterals has a mesh with `385 n` cells. The pairing of the faces comes from Tutte's theorem. |
| [cellsView](general/General/Glue.lean) | A solid of any shape and topology that is cut into star-shaped cells with even surfaces that fit together has a mesh. |

To follow the 496-cell bound backward, read [common_bounds](bicuboid-formal/formal/Bridge.lean#L70), [trident_intact](bicuboid-formal/formal/Cone/TriBound.lean#L40) and [triCore](bicuboid-formal/formal/Cone/TriMesh.lean#L42). For 488, read [star_solve](bound488/S488/Bound.lean#L19), [starCore](bound488/S488/Open.lean#L16) and [starF](bound488/S488/StarF.lean#L113). The [construction guide](../docs/construction.md) traces the cell counts through the executable implementation.

## Build from a fresh checkout

Run these commands from the **repository root**, with Python 3.12, Git, Bash and Elan on macOS or Linux. Use paths without colons. Reserve several GB outside the repository for dependencies and build products.

```sh
elan toolchain install leanprover/lean4:v4.24.0
python3.12 lean/prepare.py ../lean-deps
python3.12 lean/prove.py --packages ../lean-deps/.lake/packages --work ../lean-run --jobs 3
```

[prepare.py](prepare.py) reads the [Lake lockfile](bicuboid-formal/formal/lake-manifest.json), fetches nine pinned package revisions and gets the required Mathlib build products. It can reuse a local Mathlib cache. Repeat that command to resume an interrupted download. With a matching dependency tree already provisioned, skip preparation and pass its absolute `.lake/packages` path to [prove.py](prove.py).

Use a **new** work directory for each clean build. The build runner first checks the original source inventory, then constructs all 422 core modules in a separate directory, audits logical dependencies and runs kernel replay. The [statement checker](statement/check.sh) compiles the paper statement and checks ten axiom reports. The [check of the 488-cell bound](bound488/check.py) compiles ten more modules, audits them and replays all 433 modules. The [check of the general case](general/check.py) compiles nine modules on top of the core, audits them and replays the 422 core modules together with them. A default Lake build alone omits some of these entries.

The last lines should include

```text
Verified the extended replay.
PASS paper488 and paper482
PASS paperBounds, paper496, paper488 and paper482
Adding the general case and replaying it with the core.
...
Verified the replay of the core with the general case.
PASS the general case: Star.realizes, Star.mesh, Star.meshView, glue, cells and cellsView
```

Follow compilation in `../lean-run/bicuboid-formal/rebuild.log` and the first kernel replay in `../lean-run/bicuboid-formal/build/kernel.log`. The extended replay is printed to the terminal. For a second check of the theorems against a completed core build, reuse the same work directory and pass `--statement-only`. This repeats the extended replay.

## Audit coverage

The 422-module [core](bicuboid-formal/) is preserved byte for byte, including its two inventories and the recorded evidence used by its verifier. [BoundaryInput.lean](statement/BoundaryInput.lean) adds the statement in terms of the ten input faces. The ten modules in [bound488](bound488/README.md) import both and change neither. All 433 sources are checked by the commands above. No project object files are shipped.

The combined replay checks 11,488 distinct local declarations, including 8,800 theorem declarations. Without the ten new modules these numbers are 11,301 and 8,668. It matches 16 duplicate equation theorems against prior copies. The replay omits six compiler-generated recursion helpers. The audit finds zero references to them in the checked proof graph. The core audit and theorem reports allow only `propext`, `Classical.choice` and `Quot.sound`. This verification trusts the Lean 4.24.0 kernel and the pinned external libraries. See [ReplayProof.lean](bicuboid-formal/ReplayProof.lean) for the replay implementation.

The nine modules in [general](general/README.md) import the core and change nothing in it. They need three library modules that the core does not import, among them Tutte's theorem. Their replay covers the 422 core modules and the nine new ones: 431 modules, 23 external imports, 11,534 distinct local declarations, including 8,822 theorem declarations. The same three axioms are the only ones allowed.

For a fast check of the core inventory and **previously recorded** logs, run the following commands. This step does not compile or replay the proof.

```sh
(cd lean/bicuboid-formal && python3.12 -B check_sources.py && python3.12 -B validate.py --recorded)
```
