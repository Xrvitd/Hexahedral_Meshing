import Cone.Projective

namespace HexMesh.Cone
noncomputable section
open Set
open scoped Topology

def functional (g : Form) : H →ₗ[ℝ] ℝ where
  toFun x := g.x*x 0 + g.y*x 1 + g.z*x 2 + g.w*x 3
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp; ring

lemma functional_hom (g : Form) (x : Space) : functional g (hom x) = val g x := by
  change g.x*x 0 + g.y*x 1 + g.z*x 2 + g.w*1 = _
  rw [mul_one]
  rfl

lemma restriction (f : H →ₗ[ℝ] ℝ) :
    ∃ g : Form, ∀ x, val g x = f (hom x) := by
  let a : H := ![1,0,0,0]
  let b : H := ![0,1,0,0]
  let c : H := ![0,0,1,0]
  let e : H := ![0,0,0,1]
  refine ⟨⟨f a,f b,f c,f e⟩, fun x => ?_⟩
  have h : hom x = x 0 • a + x 1 • b + x 2 • c + e := by
    funext i
    fin_cases i <;> simp [a,b,c,e,hom]
  rw [h,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [val,smul_eq_mul]
  ring

namespace Proj
variable (L : Chart)

lemma push (g : Form) : ∃ h : Form, ∀ x ∈ good L,
    val h (act L x) = (d L x)⁻¹ * val g x := by
  obtain ⟨h,eq⟩ := restriction ((functional g).comp L.symm.toLinearMap)
  refine ⟨h, fun x hx => ?_⟩
  rw [eq]
  change functional g (L.symm (hom (act L x))) = _
  rw [back L x hx,map_smul, functional_hom, smul_eq_mul]

lemma pushCut {S F : Set Space} (hs : S ⊆ good L) (h : Cut S F) :
    Cut (act L '' S) (act L '' F) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg⟩ := push L f
  refine ⟨g,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [hg _ (hs hx)]
    exact mul_nonneg (inv_pos.mpr (show 0 < d L x from hs hx)).le (hf x hx)
  · ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,he⟩
      rw [hg _ (hs hx)] at he
      exact ⟨x,⟨hx,(mul_eq_zero.mp he).resolve_left
        (inv_pos.mpr (show 0 < d L x from hs hx)).ne'⟩,rfl⟩
    · rintro ⟨x,⟨hx,he⟩,rfl⟩
      refine ⟨⟨_,hx,rfl⟩,?_⟩
      rw [hg _ (hs hx),he,mul_zero]

lemma hom_cont : Continuous hom := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_const

lemma coord_cont (j : Fin 4) : Continuous (fun x => L (hom x) j) :=
  (continuous_apply j).comp (L.toLinearMap.continuous_of_finiteDimensional.comp hom_cont)

lemma good_open : IsOpen (good L) := isOpen_lt continuous_const (coord_cont L 3)

lemma continuous {x : Space} (hx : x ∈ good L) : ContinuousAt (act L) x := by
  apply continuousAt_pi.mpr
  intro i
  exact (coord_cont L i.castSucc).continuousAt.div (coord_cont L 3).continuousAt
    (show 0 < L (hom x) 3 from hx).ne'

lemma inside {S : Set Space} (hs : S ⊆ good L) {x : Space} (hx : x ∈ interior S) :
    act L x ∈ interior (act L '' S) := by
  have hg := hs (interior_subset hx)
  have hb := good_back L x hg
  have hm := mem_interior_iff_mem_nhds.mp hx
  rw [←inverse L x hg] at hm
  have hi : act L.symm ⁻¹' S ∈ 𝓝 (act L x) := continuous L.symm hb hm
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Filter.inter_mem hi ((good_open L.symm).mem_nhds hb)) ?_
  rintro y ⟨hy,hy'⟩
  exact ⟨_,hy,inverse L.symm _ hy'⟩

lemma int_eq {S : Set Space} (hs : S ⊆ good L) :
    interior (act L '' S) = act L '' interior S := by
  ext y
  constructor
  · intro hy
    have h := inside L.symm (safe L hs) hy
    rw [undo L hs] at h
    exact ⟨_,h,inverse L.symm _ (safe L hs (interior_subset hy))⟩
  · rintro ⟨x,hx,rfl⟩
    exact inside L hs hx

end Proj
end
end HexMesh.Cone
