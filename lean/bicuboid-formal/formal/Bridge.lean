import Cone.PlainBound
import Cone.TriBound
import Lean.Util.CollectAxioms

/- Comparing the three constructions on one input, using the union of the
   published 544 and 496 libraries. No modifications to either library. -/
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Trident Redraw
open Sweep.Equator
open Ratios Adaptive.Double
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
variable {p : Positions} {o : Space} {Ω : Set Space}

/-- Disabling the five direct projections selects the very same position
    of the tilted block in each pair. -/
theorem all_forward :
    let a : Mask := ⟨false,false,false,false,false⟩
    a.u = .forward ∧ a.v = .forward ∧ a.w = .forward ∧
      a.x = .forward ∧ a.y = .forward ∧ Plain.count a = 875 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The three direct pairs use the same mask as triCore. -/
theorem three_direct :
    let a : Mask := ⟨true,false,true,true,false⟩
    a.u = .direct ∧ a.v = .reverse ∧ a.w = .direct ∧
      a.x = .direct ∧ a.y = .forward ∧ Plain.count a = 524 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- All five independent pairs take the universal 175-cell route. -/
theorem rawPairs (g : Admissible p o) : Realizes 875 (outside p o) := by
  exact Plain.project g ⟨false,false,false,false,false⟩
    ⟨by simp,by simp,by simp,by simp,by simp⟩

/-- On the same prepared boundary, we may use independent pairs or joint
    sweeps. We do not assert that the cells of one mesh refine the other. -/
theorem twoCores (v : Vista p o Ω) (top : Same p 0 1) (mid : Same p 4 5)
    (low : Same p 6 7) (a : Advance p) (r : CanAim p) :
    Realizes 524 (outside p o) ∧ Realizes 476 (outside p o) := by
  exact ⟨Plain.project v.pic.good ⟨true,false,true,true,false⟩
    ⟨fun _ => top,by simp,fun _ => mid,fun _ => low,by simp⟩,
    triCore v top mid low a r⟩

/-- The same two layers can wrap either core in the strict branch. -/
theorem paired_shells (d : Heading p o Ω) (v : Vista p o Ω) (can : CanAim p) :
    Realizes 419 (outside p o) ∨ (Realizes 544 (outside p o) ∧ Realizes 496 (outside p o)) := by
  obtain ⟨b⟩ := lowerPlan v.pic.lower v.down v.pic.good v.pic.points
  rcases d.sign.lt_or_eq with lt|eq
  case inr => exact .inl (d.oneAxis v.down eq)
  obtain ⟨_,f⟩ := flow d v lt b
  obtain ⟨_,k⟩ := f.view
  obtain ⟨i,j⟩ := twoCores k f.top f.mid f.low f.first (f.can can)
  exact .inr ⟨f.wrap i, f.wrap j⟩
end
end HexMesh.Cone.Collar.Window

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

def SoundMesh (p : Positions) (Ω : Set Space) (n : ℕ) : Prop :=
  ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
    (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
    (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
    (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i))

/-- Identical input hypotheses, identical boundary and Q1 guarantees. -/
theorem common_bounds (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    SoundMesh p Ω 875 ∧ (∃ n ≤ 544, SoundMesh p Ω n) ∧ (∃ n ≤ 496, SoundMesh p Ω n) := by
  have ad := original (embedded e) (View.of_convex k c h) (regular r)
  refine ⟨quality_finish e k c h r (Window.rawPairs ad), ?_, trident_intact e k c h r⟩
  rcases PlainFill.solve (embedded e) k c h ad with f|f
  · exact ⟨544, le_rfl, quality_finish e k c h r f⟩
  · exact ⟨530, by decide, quality_finish e k c h r f⟩
end
end HexMesh.Cone.Shell.Original

#print axioms HexMesh.Cone.Collar.Window.all_forward
#print axioms HexMesh.Cone.Collar.Window.three_direct
#print axioms HexMesh.Cone.Collar.Window.rawPairs
#print axioms HexMesh.Cone.Collar.Window.twoCores
#print axioms HexMesh.Cone.Collar.Window.paired_shells
#print axioms HexMesh.Cone.Shell.Original.common_bounds

open Lean
set_option maxHeartbeats 50000000
run_elab do
  let env ← getEnv
  for root in [``HexMesh.Cone.Collar.Window.rawPairs,
      ``HexMesh.Cone.Shell.Original.plain544_intact,
      ``HexMesh.Cone.Shell.Original.trident_intact,
      ``HexMesh.Cone.Collar.Window.twoCores, ``HexMesh.Cone.Collar.Window.paired_shells,
      ``HexMesh.Cone.Shell.Original.common_bounds] do
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    for ax in s.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom: {ax}"
    logInfo m!"CHECKED {root}   axioms {s.axioms}"
    for n in [``HexMesh.Cone.Axes.cross, ``HexMesh.Cone.Shell.Adaptive.weights] do
      unless s.visited.contains n do throwError "expected shared construction: {n}"
    if root == ``HexMesh.Cone.Shell.Original.trident_intact then
      for n in [``HexMesh.Cone.Shell.Adaptive.Plain.project, ``HexMesh.Cone.Axes.pairedFull,
                ``HexMesh.Cone.Collar.Window.rawPairs] do
        if s.visited.contains n then throwError "unexpected direct use of baseline {n}"
    for n in [``HexMesh.Cone.Axes.cross, ``HexMesh.Cone.Shell.Adaptive.weights,
        ``HexMesh.Cone.Axes.pairedFull,
        ``HexMesh.Cone.Shell.Adaptive.Plain.project, ``HexMesh.Cone.Collar.Window.triCore,
        ``HexMesh.Cone.Collar.Window.tridentJoin, ``HexMesh.Cone.Shell.Original.quality_finish] do
      if s.visited.contains n then logInfo m!"  uses {n}"
