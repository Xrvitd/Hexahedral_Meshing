import Cone.SingleDial

namespace HexMesh.Cone.Shell.Original
open Set Collar Collar.Window Trilinear
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

/-- Applies whenever a single ten-cell collar passes the finite tests.
No universal assertion is made about finding a successful dial. -/
theorem single_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (s : Layer p q o)
    (d : Dial) (motion : d.Rails p q) (tests : Measured q o d.output) :
    ∃ t : Fin 494 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have a := original (embedded e) (View.of_convex k c h) (regular r)
  exact quality_finish e k c h r (d.single a s motion tests)

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.single_intact
