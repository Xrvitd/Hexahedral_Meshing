import Cone.NetCircuit
import Cone.Stacks

namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

theorem layered {o : Space} {d : ℕ} {p q : Positions} {m : Marking} {u : Cuts}
    (path : Stack o d p q) (ad : Admissible p o) (f : m.Circuit u q o) :
    Realizes (10*d + Marking.total u) (outside p o) := by
  induction path with
  | base => simpa only [Nat.mul_zero, zero_add] using m.circuit u ad f
  | @next j p t v h _ ih =>
    rw [show 10*(j+1)+Marking.total u = 10 + (10*j+Marking.total u) by omega]
    exact h.combine ad (ih (h.inside ad) f)

end
end HexMesh.Cone.Sweep.Net

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

theorem net_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    {d : ℕ} (s : Stack o d p q) {m : Marking} {u : Cuts}
    (check : m.Circuit u q o) :
    ∃ t : Fin (10*d + Marking.total u) → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have a := original (embedded e) (View.of_convex k c h) (regular r)
  exact quality_finish e k c h r (layered s a check)

/-- Six cancellations and one layer, conditional on a geometric certificate. -/
theorem six_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (s : Layer p q o)
    {m : Marking} (check : m.Circuit Sweep.Net.six q o) :
    ∃ t : Fin 486 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have v := net_intact e k c h r (.next s (.base q)) check
  rw [six_total] at v
  exact v

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.six_intact
#print axioms HexMesh.Cone.Shell.Original.net_intact
