import Cone.Mesh

/-! Change of chart with an everywhere positive denominator on the source set.
    No nondegeneracy hypothesis on individual faces is needed. -/
namespace HexMesh.Cone
noncomputable section
open Set
open scoped Topology

abbrev H := Fin 4 → ℝ
abbrev Chart := H ≃ₗ[ℝ] H

def hom (x : Space) : H := ![x 0,x 1,x 2,1]
def dropH (p : H) : Space := fun i => p i.castSucc / p 3

lemma hom_blend (x y : Space) (s t : ℝ) (hst : s+t=1) :
    hom (s • x + t • y) = s • hom x + t • hom y := by
  funext j
  fin_cases j <;> simp [hom,hst]

lemma hom_drop {p : H} (hp : 0 < p 3) : hom (dropH p) = (p 3)⁻¹ • p := by
  funext j
  fin_cases j <;> simp [hom,dropH,hp.ne',div_eq_mul_inv,mul_comm,Fin.castSucc]

lemma drop_hom (x : Space) : dropH (hom x) = x := by
  funext j
  fin_cases j <;> simp [dropH,hom,Fin.castSucc]

lemma drop_scale (p : H) {k : ℝ} (hk : 0 < k) : dropH (k • p) = dropH p := by
  funext i
  simp only [dropH,Pi.smul_apply,smul_eq_mul]
  exact mul_div_mul_left _ _ hk.ne'

namespace Proj
variable (L : Chart)
def d (x : Space) := L (hom x) 3
def good : Set Space := {x | 0 < d L x}
def act (x : Space) := dropH (L (hom x))

lemma back (x : Space) (hx : x ∈ good L) :
    L.symm (hom (act L x)) = (d L x)⁻¹ • hom x := by
  unfold act
  rw [hom_drop (show 0 < L (hom x) 3 from hx), map_smul,LinearEquiv.symm_apply_apply]
  rfl

lemma good_back (x : Space) (hx : x ∈ good L) : act L x ∈ good L.symm := by
  change 0 < L.symm (hom (act L x)) 3
  rw [back L x hx]
  simp only [Pi.smul_apply, smul_eq_mul, show hom x 3 = 1 from rfl,mul_one]
  exact inv_pos.mpr hx

lemma inverse (x : Space) (hx : x ∈ good L) : act L.symm (act L x) = x := by
  change dropH (L.symm (hom (act L x))) = _
  rw [back L x hx,drop_scale _ (inv_pos.mpr hx),drop_hom]

lemma inj : InjOn (act L) (good L) := by
  intro x hx y hy he
  rw [← inverse L x hx,he,inverse L y hy]

lemma safe {S : Set Space} (hs : S ⊆ good L) : act L '' S ⊆ good L.symm := by
  rintro _ ⟨x,hx,rfl⟩
  exact good_back L _ (hs hx)

lemma undo {S : Set Space} (hs : S ⊆ good L) :
    act L.symm '' (act L '' S) = S := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rwa [inverse L y (hs hy)]
  · exact fun hx => ⟨_,⟨x,hx,rfl⟩,inverse L x (hs hx)⟩

lemma deq (x y : Space) (s t : ℝ) (hst : s+t=1) :
    d L (s • x + t • y) = s*d L x + t*d L y := by
  unfold d
  rw [hom_blend x y s t hst,map_add,map_smul,map_smul]
  rfl

lemma region : Convex ℝ (good L) := by
  intro x hx y hy s t hs ht hst
  change 0 < d L _
  rw [deq L x y s t hst]
  rcases hs.eq_or_lt with h|h
  · rw [←h,show t = 1 by linarith,zero_mul,one_mul,zero_add]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht (le_of_lt hy))

lemma pre {T : Set Space} (ht : Convex ℝ T) :
    Convex ℝ {x | x ∈ good L ∧ act L x ∈ T} := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ s t hs ht' e
  have hp : 0 < d L (s • x + t • y) := region L hx hy hs ht' e
  refine ⟨hp,?_⟩
  let a := d L (s • x + t • y)
  have he : s*d L x/a + t*d L y/a = 1 := by
    rw [← add_div,← deq L x y s t e]
    exact div_self hp.ne'
  have h' := ht hx' hy' (div_nonneg (mul_nonneg hs (le_of_lt hx)) hp.le)
    (div_nonneg (mul_nonneg ht' (le_of_lt hy)) hp.le) he
  have eq : act L (s • x + t • y) =
      (s*d L x/a) • act L x + (t*d L y/a) • act L y := by
    change dropH _ = _
    have ex : 0 < L (hom x) 3 := hx
    have ey : 0 < L (hom y) 3 := hy
    funext i
    change L (hom _) i.castSucc / a = _
    rw [hom_blend x y s t e,map_add,map_smul,map_smul]
    have ha : 0 < a := hp
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,act,dropH,d]
    field_simp
  rwa [eq]

lemma image_convex {S : Set Space} (hs : S ⊆ good L) (hc : Convex ℝ S) :
    Convex ℝ (act L '' S) := by
  have eq : act L '' S = {y | y ∈ good L.symm ∧ act L.symm y ∈ S} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨good_back L x (hs hx),by rwa [inverse L x (hs hx)]⟩
    · rintro ⟨hy,hy'⟩
      exact ⟨_,hy',inverse L.symm _ hy⟩
  rw [eq]
  exact pre L.symm hc

lemma image_hull {S : Set Space} (hs : S ⊆ good L) :
    act L '' convexHull ℝ S = convexHull ℝ (act L '' S) := by
  apply Set.Subset.antisymm
  · have seed : S ⊆ {x | x ∈ good L ∧ act L x ∈ convexHull ℝ (act L '' S)} :=
      fun x hx => ⟨hs hx,subset_convexHull ℝ _ ⟨x,hx,rfl⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (convexHull_min seed (pre L (convex_convexHull ℝ _)) hx).2
  · exact convexHull_min (image_mono (subset_convexHull ℝ S))
      (image_convex L (convexHull_min hs (region L)) (convex_convexHull ℝ S))

end Proj
end
end HexMesh.Cone
