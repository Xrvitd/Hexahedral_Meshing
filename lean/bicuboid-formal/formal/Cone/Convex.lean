import Cone.Compatibility

/-! End-to-end statement for the convex bicuboid in the walkthrough.
    Embedded fixes the ten named facets. Regular requires nondegenerate
    pyramids with strictly convex planar bases. -/
namespace HexMesh.Cone.Shell
noncomputable section
open Set

theorem convex_intact {Ω : Set Space} {p : Positions} {o : Space}
    (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (regular : ∀ i, Regular p o i) :
    ∃ v : Fin 835 → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = surface p i) ∧
      (∀ i a, v i a ∈ frontier Ω → v i a ∈ range p) :=
  intact e k c h regular

/-- Same face order and hypotheses as in the earlier 8744-cell theorem.
    The number of cells is explicit in the index type. -/
theorem Original.convex_intact {Ω : Set Space} {p : Positions} {o : Space}
    (e : Original.Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Original.Regular p o i) :
    ∃ v : Fin 835 → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = Original.surface p i) ∧
      (∀ i a, v i a ∈ frontier Ω → v i a ∈ range p) :=
  Original.same_input e k c h r

end
end HexMesh.Cone.Shell
#print axioms HexMesh.Cone.Shell.convex_intact
