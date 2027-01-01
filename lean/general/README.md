# The general case in Lean

[Project](../../README.md) · [Lean overview](../README.md) · [Paper, Section 5 and Appendix F](../../Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf)

Nine modules on top of the 422-module core. They import it and change nothing in it. Claude wrote them on 31 December 2026. No person has reviewed them yet.

They are part of the build of [`lean/prove.py`](../prove.py). [check.py](check.py) compiles them with warnings as errors, audits them and sends the core together with them through the kernel: 431 modules, 11,534 local declarations, 8,822 theorems, with `propext`, `Classical.choice` and `Quot.sound` as the only axioms.

## What is proved

| Theorem | Statement in words |
| --- | --- |
| [`Sheet.free`](General/FreePair.lean) | Two pyramids on a triangle ABO, on opposite sides of its plane. The weights of A and B are common. Both base shapes and the weights of the four other corners are arbitrary. 385 cells realize the two boundaries. (`Axes.free` is the same for homogeneous corners.) |
| [`Gluing.matching`](General/Matching.lean) | Faces with four sides each are glued along their sides. If at least four sides leave every set of faces that is neither empty nor everything, and the number of faces is even, the faces can be matched in pairs of neighbours. The proof uses Tutte's theorem from Mathlib. |
| [`Surface.fourCut`](General/Surface.lean) | A closed oriented surface of quadrilaterals with a two-colouring of its vertices, connected, in which every directed side occurs once. At least four sides leave every such set of faces. |
| [`relabel`](General/Quad.lean) | A quadrilateral with crossing diagonals can be read from any corner in either direction. This changes the orientation sign in the stated way and gives a `Shape` of the core. |
| [`Pairing.realizes`](General/Paired.lean) | `2n` pyramids with one apex in `n` pairs, all weights 1. If the radial triangles outside the pairs cancel in pairs, `385 n` cells realize the sum of the oriented faces. |
| [`mesh_of_view`](General/Visible.lean) | A trace closes to a mesh on a star-shaped solid. This is `mesh_of_trace` of the core without convexity. |
| [`Surface.Star.realizes`](General/Star.lean) | The surface above with `2n` faces, with crossing diagonals, seen from a point `o` on the positive side of every face. `385 n` cells realize the oriented faces. No pairing is assumed: it comes from `Surface.fourCut` and `Gluing.matching`. No solid is mentioned. |
| [`Surface.Star.mesh`](General/Star.lean) | In addition, a compact convex solid has the union of the faces as its boundary. The `385 n` cells are a face-to-face mesh of the solid. Every face is one whole cell face, no mesh vertex on the boundary is new, and every trilinear cell map is a homeomorphism with a determinant of one sign. |
| [`Surface.Star.meshView`](General/Star.lean) | **The same for a star-shaped solid that need not be convex.** The solid is compact, `o` is an interior point, and the segment from `o` to a boundary point meets the boundary only at its end (`View` of the core). |
| [`glue`](General/Glue.lean) | Meshes of solids with disjoint interiors, whose boundary faces fit together, form a mesh of the union. |
| [`cells`](General/Glue.lean), [`cellsView`](General/Glue.lean) | A solid is cut into convex cells (`cells`) or star-shaped cells (`cellsView`). The boundary of every cell is a surface as above, and the quadrilaterals of different cells fit together. Then `385 F/2` hexahedra for every cell with `F` quadrilaterals form a face-to-face mesh of the union, which may have any shape and any topology. |
| [`Cube.mesh`](General/Cube.lean), [`Cube.meshView`](General/Cube.lean) | The unit cube meets every hypothesis of `Surface.Star.mesh` and of `Surface.Star.meshView`: the surface, the star condition, the boundary of the solid, the contacts of the faces and the view from the centre. 1,155 cells. So the hypotheses of the two theorems do not contradict each other. |

The coplanar case is included everywhere: faces may lie in one plane.

## How the hypotheses are stated

A surface is a finite type `F` of faces and a type `V` of vertices with

* `corner : F → Fin 4 → V`, the four corners of a face in the order of its orientation,
* `red : V → Bool` with `alternate`: the colour changes along every side,
* `once`: no two faces have the same directed side,
* `twice`: every directed side occurs reversed in some face,
* `connected`: from every set of faces that is neither empty nor everything a side leads out.

`Surface.Star P o` adds the positions `P : V → Space`: the open diagonals of every face meet, and `o` lies strictly on the positive side of every face.

The solid `K` enters through `View K o` or convexity, `frontier K = ⋃ f, face f`, and the two contact hypotheses of `Envelope` in the core: distinct faces meet in a common face of both (`extreme`), and no face lies in another (`proper`).

## Three proofs

**The pair.** `Axes.rim u` and `Axes.coreCover u` describe the same kind of boundary: the base and three radial triangles with patches. For a pyramid with homogeneous corners `a b c d o` the corner vectors are

| | A | B | C | D | uses |
| --- | --- | --- | --- | --- | --- |
| `rim u` | `a` | `k b` | `c / m` | `s d` | `k s m` |
| `coreCover u` | `a` | `m k b` | `z c` | `k d` | `k m z` |

So a rim with `(k, s, m)` is a core cover with `(k', m', z') = (s, k/s, 1/m)`. This is `Axes.rim_cover`. `Core.fill` turns the core cover of a pyramid into the rim of its front with the same arguments, and the value `s` of that rim does not occur in the core cover. It is free. Hence `Core.fill` can be applied again to the front, three times in all, with free values `s₀ = MK`, `s₁ = K`, `s₂ = S`, where `(K, S, M)` are the arguments of the rim of the other pyramid. After the third step the two pyramids satisfy `Axes.Hinge` with equal arguments and `Axes.cross` joins them: `3 · 109 + 58 = 385`. No mirrored conversion is used, and no equation between weights or shapes is left.

**The matching.** Count the sides that lead from a set `S` of faces to its complement. Modulo 2 this number is the sum over all sides of `s + s s'`, where `s` and `s'` are the indicators of `S` at the two faces of the side. The first term adds up to zero because a face has four sides, the second because the sides come in pairs. So the number is even. The same computation at one vertex shows that an even number of these sides end there. The number is not zero (`connected`). If it were two, the two sides would have the same two ends. Then they are one side (`once`), or they are the two sides of one edge, which start in different parts. Hence at least four sides leave `S`. With four sides for every face, removing a set `X` of faces leaves at most `|X|` odd components, which is the hypothesis of Tutte's theorem.

**Star-shaped solids.** The core joins two interior points by one segment, which needs convexity. `Visible.lean` shows that the number of cells at a point is constant on a connected piece of an open set that does not meet the boundary (`link`), and joins two interior points by the two segments through the viewpoint. At a boundary point two nearby interior points are first moved towards the viewpoint by the same factor. The moved points lie in one small ball in the interior, and the three segments stay near the boundary point (`extreme`).

## Check

Build the core first ([instructions](../README.md)). `lean/prove.py` then runs this check by itself. To repeat it alone, from the repository root:

```sh
python3 -B lean/general/check.py ../lean-run/bicuboid-formal ../lean-deps/.lake/packages \
  ~/.elan/toolchains/leanprover--lean4---v4.24.0/bin/lean --jobs 3 --replay
```

The last lines should be

```text
EXTERNAL 23 imports, trust level 0
...
TOTAL 431 modules, 11534 local declarations, 8822 theorem declarations, ...
Verified the replay of the core with the general case.
PASS the general case: Star.realizes, Star.mesh, Star.meshView, glue, cells and cellsView
```

The nine modules compile in about 20 seconds. The replay takes about six minutes. Without `--replay` the script only compiles and audits.

The check

* refuses `sorry`, `axiom`, `native_decide`, `unsafe`, options, macros and other ways around the kernel in the sources,
* allows imports from the core, from these modules and from the three library modules in [external.txt](external.txt) only (Tutte's theorem and `ZMod 2`; `lean/prepare.py` fetches them),
* requires an axiom report for every theorem in the table,
* prints the statements as Lean has them ([Audit.lean](Audit.lean)), and checks that `cells` rests on Tutte's theorem, `Sheet.free`, `Pairing.realizes`, `mesh_of_trace` and `glue`, that `Surface.Star.mesh` assumes no pairing, that `Surface.Star.meshView` and `cellsView` neither assume convexity nor use `mesh_of_trace`, and that the cube theorems use the two mesh theorems.

[check.sh](check.sh) is a short check of the three modules that need no further library module (`FreePair`, `Visible`, `Paired`). It does not audit or replay.

## What is not here

* **Theorem for all solids.** Lean has the last step: a solid that is cut into star-shaped cells with even surfaces that fit together has a mesh (`cellsView`). That every solid with an even boundary and even bounding cycles can be cut in this way is proved in words only: the tetrahedra with prescribed boundary triangles, the cuts of the edges, the patches on the triangles, the parity argument and the count `73,920 T + 3,850 F`. So is the necessity of the two conditions.
* **From a polyhedron to the hypotheses.** The two colours, the connectedness and the orientation of the surface are hypotheses. In the paper they follow from the fact that the boundary is a sphere. `View K o` is a hypothesis as well. It is not derived from the faces.
* **Instances.** The cube is the only solid that is checked against all hypotheses in Lean, and it is convex. No solid that is not convex is checked against the hypotheses of `Surface.Star.meshView`, and no decomposition against those of `cells`. A separate exact program checked the surface hypotheses outside Lean on nine inputs, one of them not convex (Appendix F.2 of the paper).
