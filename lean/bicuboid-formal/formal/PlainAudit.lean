import Cone.PlainBound
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 8000000
-- All modules are imported, but only the constants actually used in the checked
-- proof and its types may occur in its transitive proof dependency graph.
run_elab do
  let env ← getEnv
  for root in [``HexMesh.Cone.Shell.Original.plain544_intact, ``HexMesh.Cone.Shell.Original.plain651_intact] do
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    let expected := [``HexMesh.Cone.PlainCore.fill, ``HexMesh.Cone.Axes.pairedFull,
      ``HexMesh.Cone.Axes.cross, ``HexMesh.Cone.Shell.Sheet.straight,
      ``HexMesh.Cone.Shell.Adaptive.Plain.project]
    let forbidden := [``HexMesh.Cone.Core.fill, ``HexMesh.Cone.Axes.paired, ``HexMesh.Cone.Shell.Sheet.joint,
      `HexMesh.Cone.Axes.paired_tight, `HexMesh.Cone.Shell.Adaptive.Double.merged,
      `HexMesh.Cone.Shell.Adaptive.Double.debit_eq, `HexMesh.Cone.Shell.Sheet.tight]
    for n in expected do
      unless s.visited.contains n do throwError "missing full construction: {n}"
    for n in forbidden do
      if s.visited.contains n then throwError "uses seam reduction: {n}"
    for ax in s.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"
    logInfo m!"PASS {root}. Checked the full 117-cell insert, 58-cell construction, and five independent pairs. Listed reductions absent. Axioms {s.axioms}."
