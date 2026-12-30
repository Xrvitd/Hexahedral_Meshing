# A clean Lean replay for the convex bicuboid construction

The main theorem is `HexMesh.Cone.Shell.Original.trident_intact` in `formal/Cone/TriBound.lean`. The joint comparison is `HexMesh.Cone.Shell.Original.common_bounds` in `formal/Bridge.lean`. The archive contains the entire local source tree needed for these proofs and the five extensions described below. It contains no precompiled project objects.

## Check the recorded evidence

From the root of the extraction, use Python 3.10 or newer with assertions enabled.

```sh
python3 -B check_sources.py
python3 -B validate.py --recorded
```

The second command verifies the SHA-256 inventory and cross-checks the archived log records. It does not compile Lean. Checksums protect against accidental changes, not deliberate changes to the inventory and files together.

## Rebuild and replay offline

Use Lean 4.24.0, Git, a POSIX shell, and the nine existing package checkouts pinned by `formal/lake-manifest.json`. Their standard Lean library products must be available, except for the unused Cli build. The dependencies and toolchain are external prerequisites. Use absolute paths without a colon and point to the actual Lean executable, not the Elan shim. For a previously provisioned installation the following command uses the pinned toolchain.

```sh
export LEANBIN="$(cd formal && elan which lean)"
export MATHPKG="/absolute/path/to/the/existing/.lake/packages"
JOBS=4 sh verify.sh
```

The verifier does not invoke Lake, fetch packages, update dependencies or write into the dependency tree. It refuses to reuse a local `build/`. To repeat it, unpack the archive in a new directory. The verifier permits one to six concurrent single-threaded Lean processes. It writes local objects to `build/lib/`, timings to `build/times.tsv`, and per-module logs to `build/logs/`. During the rebuild, see `rebuild.log`. During kernel replay, see `build/kernel.log`. A plain Lake default build omits some standalone entries in this archive.

The included build used Lean 4.24.0 on arm64 Darwin, the pinned mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and at most five simultaneous single-threaded Lean processes for the source build. The recorded times are 656.815 seconds for compilation, 11.821 seconds for the separate dependency audit, and 374.759 seconds for kernel replay of local declarations after importing the external modules. They are observations from one host, not runtime guarantees. A few stages overlapped. The verifier runs the three steps sequentially.

## What was checked

1. Source checks validate the hashes of all 422 local modules, their import closures, the toolchain pin, and the tracked Git state of all nine local dependency checkouts. The source scan finds 2,572 explicit `decide +kernel` sites, two original `run_elab` dependency checks in `Bridge` and `PlainAudit`, and no disallowed proof markers. This scan is a supplementary diagnostic.
2. Lean elaborates all local sources into a previously absent directory. The build script clears inherited Lean paths and supplies this new object directory plus the prebuilt locked dependencies. The 441 original axiom reports include repeated reports for some theorems.
3. `Audit.lean` imports all 422 modules and traverses the logical dependencies of every safe declaration, including auxiliary declarations. It inspects 39 named theorem roots and checks 35 required and 11 excluded dependencies. The union covers 37,317 names. No unsafe or partial declaration occurs in the transitive proof graph. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. In particular there is no `sorryAx` or native-decision axiom. Lean emits six `_unsafe_rec` execution helpers for structural recursion. These are absent from all checked proofs.
4. `ReplayProof.lean` starts a new environment at trust level zero with the 20 listed external imports alone. It reads the fresh local module data in topological order. Lean's own kernel replay checks definitions, theorems and inductives, and compares the regenerated constructors and recursors. It verifies the type of every checked declaration. Of 11,280 local declaration records, 16 are additional copies of equation theorems emitted by sibling modules. The replay requires their names, universe parameters, statements, proof terms and theorem-group metadata to agree with an already checked local theorem. The six unreachable compiler helpers are omitted. The kernel replay therefore covers 11,258 distinct local declarations, of which 8,633 are theorems.
5. `validate.py` cross-checks the module inventory, dependency order, source imports, build completion, original axiom reports, required graph edges, and replay counts. The recorded evidence retains the 86 nonempty module logs and omits empty ones. Fresh runs retain all 422 logs. The external toolchain and package objects are trusted inputs. This is a replay with Lean's kernel, not an implementation of an independent proof kernel or a rebuild of mathlib.

## How to read the proof

For a quick review, read the 205-line transcript in `evidence/statements.log`. It is the output of `Statements.lean`, which prints the checked input and output predicates, theorem statements, and numerical hypotheses without adding a theorem.

| Entry | Scope |
|---|---|
| `Cone/Compatibility.lean` | `Embedded` specifies the ten closed boundary quadrilaterals, their prescribed common subfaces and proper intersections. `Regular` requires the two open diagonals to meet and affine independence of three consecutive vertices and the interior witness. Neighboring faces may be coplanar. |
| `Cone/Bricks.lean`, `Cone/Mesh.lean`, `Cone/QualityBound.lean` | `Realizes` is a certificate formed from supported cells and an oriented whole-face identity. `quality_finish` yields coverage, convex cells with the cube face lattice, disjoint interiors, whole-face contacts of all dimensions, all ten input quadrilaterals intact and no extra boundary vertices. |
| `Cone/ElementMap.lean`, `Cone/PhysicalMap.lean` | Each trilinear map is a homeomorphism of the closed reference cube onto its cell, with a strict constant sign of the Jacobian determinant on the whole cube. The orientation is per cell. |
| `Cone/TriBound.lean` | The existence result for a compact convex bicuboid over the reals. It needs an interior witness and the prescribed embedded regular quadrilaterals. It gives at most 496 cells without any tuning hypothesis. |
| `Bridge.lean`, `Reading.lean` | The same input hypotheses and output guarantees give exactly 875 cells, at most 544, and at most 496. The first two conclusions use `quality_finish` in the bridge. A separate comparison on a suitably prepared boundary gives 524 and 476 core cells. The alternatives do not have to refine one another. Reading includes the projective common-point criterion, including meetings at infinity. |
| `Cone/TriPattern.lean` | The conditional `linkedTwo_intact` assumes two valid layers and a feasible marking circuit. This is separate from the universal existence result. |
| `CornerFloor.lean`, `Cone/ShapeWall.lean` | Bounds for the normalized Frobenius condition number. The former treats any nonsingular three-column Jacobian with two given face edges up to signs and order, the optimum over the third column for one corner, and the strict S08 threshold of 1,599. The latter bounds the span of any intact wall in a slab given the stated corner conditions for any covered domain. |
| `ThinSample.lean`, `FiniteOrbit.lean` | Exact finite checks on written input rows, signatures, and projective witnesses. |
| `Relayer.lean`, `LargeRows.lean` | Conditional transport of a valid core mesh under the specified invertible charts, update rules, positive scales and denominators. Separate integer checks on the sample data cover determinants, the scaled matrix identity, the twelve rays, collar rows, both replacement collars and their supporting inequalities. |

The general three-ball reduction, nonconvex inputs, the Python mesher, numerical parameter search, extraction of finite tables and matching of actual disk meshes to the mathematical witnesses are outside these statements. In particular, the finite integer checks and the real-coordinate transport theorem are separate. The comparison of exported meshes is recorded in the experiment materials. A separate finite correspondence certificate for the indexed comparison, `Incidence.lean`, belongs to those materials and is not counted in the 422 modules here.

## Provenance

The 375 local sources in the 496 release coincide byte for byte with their counterparts in the 417-module bridge. The 544 release has 289 modules. Of these, 249 are shared with the 496 release. Of the 40 additional modules, 39 are necessary for the bridge import closure and one is the standalone `PlainAudit`. The bridge also supplies `Reading.lean` and `Bridge.lean`. A separate older 875 library is unnecessary. The five added modules are `CornerFloor`, `FiniteOrbit`, `ThinSample`, `Relayer` and `LargeRows`. No original proof was edited.

The exact input archive hashes and file list are recorded in `formal/provenance.json` and `formal/SOURCE_SHA256SUMS`. The archive is self-contained with respect to local Lean sources. If all three original archives are also available, the following optional command reconstructs a second source tree and compares it with this one.

```sh
python3 -B stage.py /path/to/bicuboid-tog-companion.zip /path/to/stress-extension.zip /path/to/large-replay.zip --dst restaged
diff -r formal restaged
```
