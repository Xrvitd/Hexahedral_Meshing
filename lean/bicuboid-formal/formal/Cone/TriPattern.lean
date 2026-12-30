import Cone.NetBound

namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

/-- The six joints CB, We, fg, RI, WR, uv. Coordinates and rates may vary. -/
def linked : Cuts := fun i j =>
  (i == 1 && j == 2) || (i == 4 && j == 12) || (i == 13 && j == 14) ||
  (i == 11 && j == 8) || (i == 4 && j == 8) || (i == 17 && j == 16)

lemma linked_total : Marking.total linked = 476 := by decide

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem linkedOne_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Stack o 1 p q) {m : Marking}
    (check : m.Circuit Sweep.Net.linked q o) :
    ∃ t : Fin 486 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := net_intact e k c h r s check
  rw [linked_total] at v
  exact v

theorem linkedTwo_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Stack o 2 p q) {m : Marking}
    (check : m.Circuit Sweep.Net.linked q o) :
    ∃ t : Fin 496 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := net_intact e k c h r s check
  rw [linked_total] at v
  exact v

end
end HexMesh.Cone.Shell.Original

