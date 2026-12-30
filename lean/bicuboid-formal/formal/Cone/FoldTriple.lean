import Cone.BridgeBound
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

def tripleSeven : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 11 && j == 10) ||
  (i == 3 && j == 12) ||
  (i == 13 && j == 14) ||
  (i == 15 && j == 16)

lemma tripleSeven_cost : Marking.foldCount tripleSeven = 410 := by decide

def tripleSevenAlt : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 13 && j == 8) ||
  (i == 11 && j == 10) ||
  (i == 3 && j == 12) ||
  (i == 15 && j == 16)

lemma tripleSevenAlt_cost : Marking.foldCount tripleSevenAlt = 410 := by decide

def tripleEight : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 13 && j == 8) ||
  (i == 11 && j == 10) ||
  (i == 3 && j == 12) ||
  (i == 13 && j == 14) ||
  (i == 15 && j == 16)

lemma tripleEight_cost : Marking.foldCount tripleEight = 402 := by decide

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem tripleSeven_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.tripleSeven q o) :
    ∃ t : Fin 420 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [tripleSeven_cost] at v
  exact v

theorem tripleSevenAlt_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.tripleSevenAlt q o) :
    ∃ t : Fin 420 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [tripleSevenAlt_cost] at v
  exact v

theorem tripleEight_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.tripleEight q o) :
    ∃ t : Fin 412 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [tripleEight_cost] at v
  exact v

end
end HexMesh.Cone.Shell.Original


#print axioms HexMesh.Cone.Shell.Original.tripleSeven_intact
#print axioms HexMesh.Cone.Shell.Original.tripleSevenAlt_intact
#print axioms HexMesh.Cone.Shell.Original.tripleEight_intact
