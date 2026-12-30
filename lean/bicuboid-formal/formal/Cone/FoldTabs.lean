import Cone.FoldNet
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

def fourJoints : Cuts := fun i j =>
  (i == 1 && j == 0) ||
  (i == 6 && j == 10) ||
  (i == 13 && j == 0) ||
  (i == 3 && j == 12)

lemma fourJoints_cost : Marking.foldCount fourJoints = 434 := by decide


end
end HexMesh.Cone.Sweep.Net


namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}


theorem fourJoints_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.fourJoints q o) :
    ∃ t : Fin 444 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [fourJoints_cost] at v
  exact v

end
end HexMesh.Cone.Shell.Original

#print axioms HexMesh.Cone.Shell.Original.fourJoints_intact
