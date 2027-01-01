import General.Glue
import General.Cube
import Lean.Util.CollectAxioms

/-! Run by `check.py`. This file adds nothing to the proof. It inspects the compiled modules. -/
open Lean Meta HexMesh.Cone
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

run_elab do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  -- Every declaration of the new modules.
  let mut mods := 0
  let mut decls := 0
  let mut thms := 0
  let mut seen : CollectAxioms.State := {}
  for i in [0:env.header.moduleNames.size] do
    unless (`General).isPrefixOf env.header.moduleNames[i]! do continue
    mods := mods + 1
    for c in env.header.moduleData[i]!.constants do
      if let .axiomInfo _ := c then throwError "axiom {c.name}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial {c.name}"
      decls := decls + 1
      if let .thmInfo _ := c then thms := thms + 1
      let (_, s) := ((CollectAxioms.collect c.name).run env).run seen
      seen := s
  for a in seen.axioms do
    unless allowed.contains a do throwError "axiom {a}"
  logInfo m!"NEW modules {mods}, declarations {decls}, theorems {thms}, axioms {seen.axioms}"
  -- The statements, as Lean has them.
  for n in [``Shell.Sheet.free, ``General.Surface.Star.realizes, ``General.Surface.Star.mesh,
      ``General.mesh_of_view, ``General.Surface.Star.meshView, ``General.glue, ``General.cells,
      ``General.cellsView, ``General.Cube.realizes, ``General.Cube.meshView] do
    let some c := env.find? n | throwError "{n} is missing"
    let .thmInfo _ := c | throwError "{n} is not a theorem"
    logInfo m!"STATEMENT {n}\n{c.type}"
  -- What the last theorem rests on.
  let (_, s) := ((CollectAxioms.collect ``General.cells).run env).run {}
  for n in [``SimpleGraph.tutte, ``General.Gluing.matching, ``General.Surface.fourCut,
      ``Axes.free, ``Shell.Sheet.free, ``General.Pairing.realizes, ``General.Surface.Star.pairing,
      ``mesh_of_trace, ``General.glue] do
    unless s.visited.contains n do throwError "not used: {n}"
  -- No pairing of the faces is left as a hypothesis.
  let some star := env.find? ``General.Surface.Star.mesh | throwError "Star.mesh is missing"
  if star.type.find? (fun e => e.isConstOf ``General.Pairing) |>.isSome then
    throwError "Star.mesh still assumes a pairing"
  -- The star-shaped case does not pass through convexity.
  for n in [``General.Surface.Star.meshView, ``General.cellsView] do
    let some c := env.find? n | throwError "{n} is missing"
    if c.type.find? (fun e => e.isConstOf ``Convex) |>.isSome then
      throwError "{n} still assumes convexity"
    let (_, u) := ((CollectAxioms.collect n).run env).run {}
    unless u.visited.contains ``General.mesh_of_view do throwError "{n} does not use mesh_of_view"
    unless u.visited.contains ``SimpleGraph.tutte do throwError "{n} does not use Tutte's theorem"
    if u.visited.contains ``mesh_of_trace then throwError "{n} uses mesh_of_trace"
    if u.visited.contains ``Trace.Ready.mesh then throwError "{n} uses the convex closing step"
  let (_, t) := ((CollectAxioms.collect ``General.Cube.realizes).run env).run {}
  unless t.visited.contains ``General.Surface.Star.realizes do throwError "the cube is not used"
  -- The cube meets all hypotheses of both mesh theorems.
  let (_, m) := ((CollectAxioms.collect ``General.Cube.mesh).run env).run {}
  unless m.visited.contains ``General.Surface.Star.mesh do throwError "Cube.mesh"
  let (_, m) := ((CollectAxioms.collect ``General.Cube.meshView).run env).run {}
  unless m.visited.contains ``General.Surface.Star.meshView do throwError "Cube.meshView"
  logInfo "USES Tutte's theorem, the free pair, the pairing, mesh_of_trace, mesh_of_view and glue"
