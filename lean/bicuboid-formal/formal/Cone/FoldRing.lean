import Cone.FoldDouble
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

def ringTen : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 9 && j == 10) ||
  (i == 11 && j == 10) ||
  (i == 6 && j == 10) ||
  (i == 11 && j == 8) ||
  (i == 3 && j == 12) ||
  (i == 15 && j == 16) ||
  (i == 13 && j == 0)

lemma ringTen_cost : Marking.foldCount ringTen = 386 := by decide

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem ringTen_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.ringTen q o) :
    ∃ t : Fin 396 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [ringTen_cost] at v
  exact v

end
end HexMesh.Cone.Shell.Original


#print axioms HexMesh.Cone.Shell.Original.ringTen_intact
