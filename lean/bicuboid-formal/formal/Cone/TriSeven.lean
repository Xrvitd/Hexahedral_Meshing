import Cone.TriPattern

namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

/-- Add either a joint across the upper ring or one across WX.
The circuit premises are checked independently for each pattern. -/
def withKJ : Cuts := fun i j => linked i j || (i == 9 && j == 10)
def withWX : Cuts := fun i j => linked i j || (i == 4 && j == 7)

lemma withKJ_total : Marking.total withKJ = 468 := by decide
lemma withWX_total : Marking.total withWX = 468 := by decide

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem upperContact_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Stack o 2 p q) {m : Marking}
    (check : m.Circuit Sweep.Net.withKJ q o) :
    ∃ t : Fin 488 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := net_intact e k c h r s check
  rw [withKJ_total] at v
  exact v

theorem acrossWaist_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (s : Stack o 1 p q) {m : Marking}
    (check : m.Circuit Sweep.Net.withWX q o) :
    ∃ t : Fin 478 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := net_intact e k c h r s check
  rw [withWX_total] at v
  exact v

end
end HexMesh.Cone.Shell.Original

