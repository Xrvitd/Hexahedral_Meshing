import Cone.FoldTriple
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

def twiceThree : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 9 && j == 10) ||
  (i == 11 && j == 10) ||
  (i == 6 && j == 10) ||
  (i == 11 && j == 8) ||
  (i == 3 && j == 12) ||
  (i == 15 && j == 16)

lemma twiceThree_cost : Marking.foldCount twiceThree = 394 := by decide

def twiceThreeSide : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 9 && j == 10) ||
  (i == 11 && j == 10) ||
  (i == 6 && j == 10) ||
  (i == 13 && j == 8) ||
  (i == 3 && j == 12) ||
  (i == 15 && j == 16)

lemma twiceThreeSide_cost : Marking.foldCount twiceThreeSide = 394 := by decide

def twiceThreeTop : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 9 && j == 10) ||
  (i == 11 && j == 10) ||
  (i == 6 && j == 10) ||
  (i == 3 && j == 12) ||
  (i == 13 && j == 14) ||
  (i == 15 && j == 16)

lemma twiceThreeTop_cost : Marking.foldCount twiceThreeTop = 394 := by decide

def twiceThreeMid : Cuts := fun i j =>
  (i == 1 && j == 2) ||
  (i == 1 && j == 0) ||
  (i == 1 && j == 5) ||
  (i == 9 && j == 10) ||
  (i == 11 && j == 10) ||
  (i == 6 && j == 10) ||
  (i == 13 && j == 8) ||
  (i == 3 && j == 12) ||
  (i == 13 && j == 14)

lemma twiceThreeMid_cost : Marking.foldCount twiceThreeMid = 394 := by decide

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem twiceThree_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.twiceThree q o) :
    ∃ t : Fin 404 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [twiceThree_cost] at v
  exact v

theorem twiceThreeSide_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.twiceThreeSide q o) :
    ∃ t : Fin 404 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [twiceThreeSide_cost] at v
  exact v

theorem twiceThreeTop_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.twiceThreeTop q o) :
    ∃ t : Fin 404 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [twiceThreeTop_cost] at v
  exact v

theorem twiceThreeMid_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Layer p q o) {m : Marking} (check : m.FoldCircuit Sweep.Net.twiceThreeMid q o) :
    ∃ t : Fin 404 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := fold_net_intact e k c h r (.next s (.base q)) check
  rw [twiceThreeMid_cost] at v
  exact v

end
end HexMesh.Cone.Shell.Original


#print axioms HexMesh.Cone.Shell.Original.twiceThree_intact
#print axioms HexMesh.Cone.Shell.Original.twiceThreeSide_intact
#print axioms HexMesh.Cone.Shell.Original.twiceThreeTop_intact
#print axioms HexMesh.Cone.Shell.Original.twiceThreeMid_intact
