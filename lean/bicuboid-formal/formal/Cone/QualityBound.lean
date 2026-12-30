import Cone.PortBound
import Cone.PhysicalMap

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

/-- The same intact boundary with a nonvanishing Q1 determinant for each brick. -/
lemma quality_finish {n : ℕ} (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (v : Realizes n (outside p o)) :
    ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  obtain ⟨t,eq⟩ := v.proof
  let b := enclose (embedded e) (regular r) eq
  have mesh := mesh_of_trace (b.trace 0) k.isClosed c (interior_subset h)
  refine ⟨t.v,mesh,?_,(embedded e).no_boundary_points mesh b.full,fun i =>
    ⟨signed (t.frame i),physical (t.frame i)⟩⟩
  intro i
  obtain ⟨j,s,g⟩ := b.full (order.symm i)
  exact ⟨j,s,g.trans (by rw [same_surface,order.apply_symm_apply])⟩

theorem quality_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 504, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  obtain ⟨n,hn,proof⟩ := Window.port_solve (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))
  exact ⟨n,hn,quality_finish e k c h r proof⟩
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.quality_intact
