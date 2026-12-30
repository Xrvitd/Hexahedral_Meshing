import Cone.StrandBound
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

def strandFour : Cuts := fun i j =>
  (i == 3 && j == 12) ||
  (i == 11 && j == 10) ||
  (i == 15 && j == 2) ||
  (i == 4 && j == 8)

lemma strandFour_cost : Marking.strandCount strandFour = 376 := by decide

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem strandFour_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Stack o 2 p q) {m : Marking} (check : m.StrandCircuit Sweep.Net.strandFour q o) :
    ∃ t : Fin 396 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := strand_net_intact e k c h r s check
  rw [strandFour_cost] at v
  exact v

end
end HexMesh.Cone.Shell.Original


#print axioms HexMesh.Cone.Shell.Original.strandFour_intact
