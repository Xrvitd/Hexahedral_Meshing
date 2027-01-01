# From ten prescribed faces to Theorem 3.1

Start at the end of [BoundaryInput.lean](BoundaryInput.lean). The namespace is `HexMesh.Cone.Shell.Original.Boundary`.

* `paperBounds` states the input in full. It gives a mesh of exactly 875 cells, a second bound of at most 544 and a third bound of at most 496, all on the same input. These are existence claims. No common refinement or minimum count is asserted.
* `paper496` spells out the output. The same statement with 488 cells is `paper488` in [bound488](../bound488/README.md). The cells form a geometric mesh. Each prescribed quad is an entire cell face. Every boundary vertex is one of the input vertices. The trilinear maps are regular and are homeomorphisms onto their cells.

## What the reader has to check

Use the [ten prescribed cycles](../bicuboid-formal/formal/Cone/Compatibility.lean#L69) on a compact convex solid with nonempty interior. Form the convex hull of each cycle's four vertices. Check that their union is the boundary, that any two such hulls intersect exactly in the convex hull of their shared vertices (empty for disjoint labels), and that the two open diagonals of each cycle meet. Coplanar neighboring quads are allowed.

Why do these simple tests suffice?

1. **Distinct vertices.** For any two different labels, the face table supplies two disjoint faces containing one label each. The two points cannot coincide. See `differentLabels` and `distinctVertices`.
2. **No collapsed quad.** In the cycle ABCD, the neighboring faces across AB and CD are disjoint. The same holds across BC and DA. If the four points were collinear, the first pair of edges would leave a gap. Both edges of the second pair would cover that gap. The open diagonal crossing now ensures a strictly convex planar quad. See `sideTable`, `noLine` and `independentCorners`.
3. **An arbitrary interior apex works.** A dependence involving an interior point with nonzero coefficient would put a convex combination with positive interior weight on the boundary. See `fullFrame` and `regular`.
4. **All contacts are proper faces.** Use positive homogeneous lifts for which A + C = B + D. Seek a linear form that vanishes at the shared corners and is positive elsewhere. If the other quad misses m corners on AC and n on BD, assign n to each missed corner on AC and m to each missed corner on BD. Both diagonal sums are mn. The face table gives m,n > 0. The form therefore exists and exposes precisely the prescribed contact, including the empty case. See `diagonalTable`, `assign`, `separateCornerValues` and `boundaryContact`.

The lemma `hypotheses` supplies `Embedded` and `Regular` to `common_bounds` in [Bridge.lean](../bicuboid-formal/formal/Bridge.lean#L70). The ten axiom reports at the end of the file concern the real-coordinate proof. The executable mesher and the separate tests on rounded coordinates have their own checks.

## Verify the statement

Follow the [replay instructions](../README.md) from the repository root. The driver compiles [BoundaryInput.lean](BoundaryInput.lean) against the rebuilt core. The [checker](check.sh) uses a temporary directory for the extra module and leaves the 422-module source tree unchanged. With `--replay` it sends these 423 modules through the kernel. The driver replays them later, together with the ten modules for 488 cells.
