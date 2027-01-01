# The 488-cell bound in Lean

[Lean guide](../README.md) · [Final theorems](S488/Bound.lean#L62) · [Statement with 496 cells](../statement/BoundaryInput.lean#L442) · [Construction guide](../../docs/construction.md#4-save-eight-more-cells)

Ten modules on top of the unchanged core and the unchanged [paper statement](../statement/BoundaryInput.lean). Both theorems live in the namespace `HexMesh.Cone.Shell.Original.Boundary`.

* **`paper488`** has the hypotheses and the conclusion of `paper496` with the number 488. The [audit](Audit.lean) compares the two statements as Lean expressions.
* **`paper482`** gives at most 482 cells under one more hypothesis. `ABDX` or `KRJZ` has volume zero, which means that one end lies in one plane with its four neighbors.

The labels are A, B, C, D = 3, 2, 1, 0 on the first cap, X, Y, Z, W = 7, 6, 5, 4 on the waist and I, J, K, R = 11, 10, 9, 8 on the second cap.

## What changes

Only one pair of pyramids and the choice of the apex change. In the 159-cell block, the three sweeps around the tilted cell form a chain and share two interfaces. Here three exposed faces of the tilted cell meet at one new vertex, and their sweeps start from one common pole. They share the three interfaces around that vertex, so each sweep needs 50 cells and the block needs 1 + 3 · 50 = 151.

| Case | Outer cells | Pairs 1 and 3 | Pair 2 | Pairs 4 and 5 | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two open ends | 20 | 108 | **151** | 209 | **488** |
| One coplanar end | 6 | 108 | 58 | 159 + **151** | **482** |

A common pole exists under a sign condition. Let the tilted cell stand on `ABYZ`, let `A + C = mB + D` and `A + Y = B + Z` be the diagonal relations of the two faces, and write `D = αA + βB − λZ + ωO`. A star around the new vertex above `B` needs `α > 1 + m`. A star around the vertex above `A`, with the cell on the other face, needs `β + λ > 1`. With two open ends, a suitable apex `O` gives the condition on pair 2. With a coplanar end, one of the two orders of pair 5 satisfies it for every apex.

## The modules

| Module | Content | Replaces |
| --- | --- | --- |
| [Knob](S488/Knob.lean) | The free numbers of the tilted cell and of the common pole exist | |
| [Hub](S488/Hub.lean) | A disk with two open interfaces costs 50 cells together with its partner. Uses `Equator.Route.travel` from the core | |
| [CellW](S488/CellW.lean) | The tilted cell on the first face with its corners, new faces and visibility | |
| [StarW](S488/StarW.lean) | `starW`, 151 cells if `β + λ > 1` | |
| [StarF](S488/StarF.lean) | `starF`, 151 cells if `α > 1 + m` | |
| [Pair](S488/Pair.lean) | `flex_star`, the same for two pyramids of the solid. `tip_lit` and `waist_lit` derive the two conditions from signs of volumes | `flex_pair` |
| [Aim](S488/Aim.lean) | `aimStar`, one apex serves the 108-cell block and the star | `aimLit` |
| [Open](S488/Open.lean) | Two open ends, 20 + 108 + 151 + 209 = 488 | `triCore`, `triOpen`, `triEnd` |
| [Coplanar](S488/Coplanar.lean) | One coplanar end, 6 + 108 + 58 + 159 + 151 = 482 | `thread_mesh`, `Dial.fill` |
| [Bound](S488/Bound.lean) | The two theorems | `trident_intact` |

A proof in words is in Appendix C of the [paper](../../Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf).

## Check it

`prove.py` in the parent folder builds the core and then runs this check with a kernel replay. To repeat only this part against a finished core build, run the following from the repository root.

```sh
python3.12 lean/bound488/check.py ../lean-run/bicuboid-formal ../lean-deps/.lake/packages "$(elan which lean)"
```

[check.py](check.py) compiles the statement and the ten modules in a temporary folder with warnings as errors, checks 22 axiom reports and runs the [audit](Audit.lean). This takes less than a minute. The audit also confirms that `paper488` uses both star theorems and no longer uses `triCore`, `thread_mesh` or `trident_intact`. Add `--replay` to send all 433 modules through the kernel again, which takes about five minutes.
