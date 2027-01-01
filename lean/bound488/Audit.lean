import S488.Bound
import Lean.Util.CollectAxioms

/-! Run by `check.py`. This file adds nothing to the proof. It inspects the compiled modules. -/
open Lean Meta HexMesh.Cone
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

/-- Replace the number 496 in an expression. -/
def withBound (n : Nat) (e : Expr) : Expr :=
  e.replace fun x => if x == mkRawNatLit 496 then some (mkRawNatLit n) else none

run_elab do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  -- Every declaration of the new modules.
  let mut mods := 0
  let mut decls := 0
  let mut thms := 0
  let mut seen : CollectAxioms.State := {}
  for i in [0:env.header.moduleNames.size] do
    unless (`S488).isPrefixOf env.header.moduleNames[i]! do continue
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
  -- `paper488` is `paper496` with another number.
  let some old := env.find? ``Shell.Original.Boundary.paper496 | throwError "paper496 is missing"
  let some new := env.find? ``Shell.Original.Boundary.paper488 | throwError "paper488 is missing"
  unless withBound 488 old.type == new.type && old.type != new.type do
    throwError "paper488 and paper496 differ in more than the number"
  logInfo "SAME statement as paper496, with 488 in the place of 496"
  -- `paper482` is `paper496` with another number and one more hypothesis, which is printed.
  let some flat := env.find? ``Shell.Original.Boundary.paper482 | throwError "paper482 is missing"
  forallTelescope flat.type fun xs body => do
    unless xs.size == 9 && withBound 482 old.type == (← mkForallFVars xs.pop body) do
      throwError "paper482 and paper496 differ in more than the number and one hypothesis"
    logInfo m!"FLAT statement as paper496, with 482 and the extra hypothesis {← inferType xs.back!}"
  -- What the proof uses, and what it no longer uses.
  let (_, s) := ((CollectAxioms.collect ``Shell.Original.Boundary.paper488).run env).run {}
  for n in [``Sweep.Star.starW, ``Sweep.Star.starF, ``Collar.Window.aimStar,
      ``Collar.Window.starCore, ``Shell.Adaptive.thread_star, ``Collar.Window.tridentJoin,
      ``Shell.Adaptive.Double.merged] do
    unless s.visited.contains n do throwError "not used: {n}"
  for n in [``Collar.Window.triCore, ``Shell.Adaptive.thread_mesh,
      ``Shell.Original.trident_intact] do
    if s.visited.contains n then throwError "still used: {n}"
  logInfo "USES both stars and the new apex, and none of triCore, thread_mesh, trident_intact"
