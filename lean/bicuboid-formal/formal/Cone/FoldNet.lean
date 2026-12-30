import Cone.FoldBound
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Marking
variable (m : Marking) (u : Cuts)

/-- The bridge has already consumed the two faces along WX.
The last pair may use a slanted cap, with an arbitrary common seam set. -/
structure FoldCircuit (p : Positions) (o : Space) : Prop where
  boundary : ∀ i : Shell.Id, m.x i.val = p i
  link : m.bridge (sense p o 0)
  roof : m.connect u (sense p o 0) 3 2 1 0 6 7
  east : m.connect u (sense p o 0) 6 5 1 2 9 10
  back : m.connect u (sense p o 0) 4 0 1 5 13 8
  base : m.connect u (sense p o 0) 9 8 4 5 11 10
  west : m.connect u (-sense p o 0) 11 7 6 10 3 12
  last : m.Elbow u (sense p o 0) 13 12 11 8 3 0 14 15 16 17

def foldCount (k : Cuts) :=
  1 + (count k 3 2 1 0 6 7 + count k 6 5 1 2 9 10 + count k 4 0 1 5 13 8 +
       count k 9 8 4 5 11 10 + count k 11 7 6 10 3 12 +
       tiltedCost k 13 12 11 8 3 0 14 15 16 17)

theorem foldCircuit {p : Positions} {o : Space} (ad : Admissible p o)
    (b : m.FoldCircuit u p o) : Realizes (foldCount u) (outside p o) := by
  have nz := ad.2.1 0
  have h0 := m.bound u nz b.roof
  have h1 := m.bound u nz b.east
  have h2 := m.bound u nz b.back
  have h3 := m.bound u nz b.base
  have h4 := m.bound u (neg_ne_zero.mpr nz) b.west
  have h5 := m.tilt u nz b.last
  apply m.complete u ad b.boundary b.link
  apply (((((h0.add h1).add h2).add h3).add h4).add h5).pointwise
  intro z
  unfold saddle
  ring
end Marking

theorem foldLayered {o : Space} {d : ℕ} {p q : Positions} {m : Marking} {u : Cuts}
    (path : Stack o d p q) (ad : Admissible p o) (f : m.FoldCircuit u q o) :
    Realizes (10*d + Marking.foldCount u) (outside p o) := by
  induction path with
  | base => simpa only [Nat.mul_zero, zero_add] using m.foldCircuit u ad f
  | @next j p t v h _ ih =>
    rw [show 10*(j+1)+Marking.foldCount u = 10 + (10*j+Marking.foldCount u) by omega]
    exact h.combine ad (ih (h.inside ad) f)

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem fold_net_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    {d : ℕ} (s : Stack o d p q) {m : Marking} {u : Cuts}
    (check : m.FoldCircuit u q o) :
    ∃ t : Fin (10*d + Marking.foldCount u) → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have a := original (embedded e) (View.of_convex k c h) (regular r)
  exact quality_finish e k c h r (foldLayered s a check)

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.fold_net_intact
