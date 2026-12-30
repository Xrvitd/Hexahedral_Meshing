import Cone.Coning

namespace HexMesh.Cone
noncomputable section
open Set
lemma Mesh.wall {I : Type} {v : I → Corner → Space} {K : Set Space}
    (h : Mesh v K) (i : I) (s : Side) : Cut (body (v i)) (wallQuad (v i) s) := by
  apply (h.faces _ _).mpr
  refine ⟨fun c => OnSide c s,?_,rfl⟩
  intro c hc
  obtain ⟨b,hb,e⟩ := hc s.1
  exact e.symm.trans hb
end
end HexMesh.Cone

namespace HexMesh.Cone
noncomputable section
open Set
variable {I : Type} {v : I → Corner → Space} {Ω : Set Space}

/-- Even a zero-dimensional contact cannot introduce an extra boundary point. -/
lemma Mesh.vertex_transfer (m : Mesh v Ω) (i j : I) (c : Corner) (h : v i c ∈ body (v j)) :
    v i c ∈ (body (v j)).extremePoints ℝ := by
  apply (m.contact j i).extreme.extremePoints_subset_extremePoints
  rw [inter_comm,(m.contact i j).extreme.extremePoints_eq,m.vertices]
  exact ⟨⟨Proj.vsub _ _,h⟩,mem_range_self _⟩

lemma Mesh.no_split (m : Mesh v Ω) {S : Set Space} {j : I} {s : Side}
    (e : wallQuad (v j) s = convexHull ℝ S)
    (i : I) (c : Corner) (h : v i c ∈ convexHull ℝ S) : v i c ∈ S := by
  have ht := (m.wall j s).extreme
  rw [e] at ht
  apply extremePoints_convexHull_subset (𝕜:=ℝ)
  rw [ht.extremePoints_eq]
  exact ⟨h,m.vertex_transfer i j c (ht.subset h)⟩

namespace Shell
variable {p : Positions} {o : Space}

lemma Embedded.no_boundary_points (e : Embedded p Ω) (m : Mesh v Ω)
    (full : ∀ i, ∃ j s, wallQuad (v j) s = surface p i)
    (i : I) (c : Corner) (h : v i c ∈ frontier Ω) : v i c ∈ range p := by
  rw [e.skin,mem_iUnion] at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,s,eq⟩ := full j
  exact image_subset_range p _ (m.no_split eq i c hj)

theorem intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (regular : ∀ i, Regular p o i) :
    ∃ v : Fin 835 → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = surface p i) ∧
      (∀ i a, v i a ∈ frontier Ω → v i a ∈ range p) := by
  obtain ⟨v,m,t⟩ := visible_bicuboid e (View.of_convex k c h) c regular
  exact ⟨v,m,t,e.no_boundary_points m t⟩
end Shell
end
end HexMesh.Cone
