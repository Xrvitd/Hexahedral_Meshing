import Cone.FoldTabs
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

def creaseSix : Cuts := fun i j =>
  (i == 1 && j == 0) ||
  (i == 6 && j == 10) ||
  (i == 13 && j == 0) ||
  (i == 11 && j == 8) ||
  (i == 3 && j == 12) ||
  (i == 15 && j == 16)

lemma creaseSix_cost : Marking.foldCount creaseSix = 418 := by decide

def creaseSixAlt : Cuts := fun i j =>
  (i == 3 && j == 0) ||
  (i == 6 && j == 10) ||
  (i == 13 && j == 0) ||
  (i == 11 && j == 8) ||
  (i == 3 && j == 12) ||
  (i == 15 && j == 14)

lemma creaseSixAlt_cost : Marking.foldCount creaseSixAlt = 418 := by decide


end
end HexMesh.Cone.Sweep.Net


namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}


theorem creaseSix_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.creaseSix q o) :
    ∃ t : Fin 428 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [creaseSix_cost] at v
  exact v

theorem creaseSixAlt_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.creaseSixAlt q o) :
    ∃ t : Fin 428 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [creaseSixAlt_cost] at v
  exact v

end
end HexMesh.Cone.Shell.Original

#print axioms HexMesh.Cone.Shell.Original.creaseSix_intact
#print axioms HexMesh.Cone.Shell.Original.creaseSixAlt_intact
