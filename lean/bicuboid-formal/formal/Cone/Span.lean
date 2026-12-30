import Cone.Adaptive

/-! Homogeneous coordinates for a ring of quadrilaterals.
Only positive weights may be removed when normalizing a vertex. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Set Proj

def Diag (a b c d : H) : Prop :=
  ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
    α • a + γ • c = β • b + δ • d

def plane (a b c : H) : H →ₗ[ℝ] ℝ where
  toFun := vol a b c
  map_add' _ _ := by simp only [vol,asRow,four,det3,Pi.add_apply]; ring
  map_smul' _ _ := by simp only [vol,asRow,four,det3,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

variable {a b c d e f g h : H}
lemma swap₁ (a b c d : H) : vol a b c d = -vol b a c d := by
  simp only [vol,four,det3]; ring
lemma swap₂ (a b c d : H) : vol a b c d = -vol a c b d := by
  simp only [vol,four,det3]; ring
lemma swap₃ (a b c d : H) : vol a b c d = -vol a b d c := by
  simp only [vol,four,det3]; ring
lemma cycle (a b c d : H) : vol a b c d = vol a c d b := by
  rw [swap₂,swap₃ a c b d,_root_.neg_neg]
@[simp] lemma on₁ (a b c : H) : vol a b c a = 0 := by simp only [vol,four,det3]; ring
@[simp] lemma on₂ (a b c : H) : vol a b c b = 0 := by simp only [vol,four,det3]; ring
@[simp] lemma on₃ (a b c : H) : vol a b c c = 0 := by simp only [vol,four,det3]; ring
@[simp] lemma p₁ (a b c : H) : plane a b c a = 0 := on₁ _ _ _
@[simp] lemma p₂ (a b c : H) : plane a b c b = 0 := on₂ _ _ _
@[simp] lemma p₃ (a b c : H) : plane a b c c = 0 := on₃ _ _ _
lemma vadd (a b c d e : H) : vol a b c (d+e) = vol a b c d + vol a b c e :=
  (plane a b c).map_add _ _
lemma vsub (a b c d e : H) : vol a b c (d-e) = vol a b c d - vol a b c e :=
  (plane a b c).map_sub _ _
lemma vmul (a b c d : H) (u : ℝ) : vol a b c (u • d) = u * vol a b c d :=
  (plane a b c).map_smul _ _
lemma sig_drop (ha : 0 < a 3) (hb : 0 < b 3) (hc : 0 < c 3) (hd : 0 < d 3) :
    sgn (orient (dropH a) (dropH b) (dropH c) (dropH d)) = sgn (vol a b c d) := by
  rw [orient,hom_drop ha,hom_drop hb,hom_drop hc,hom_drop hd]
  exact vol_sgn _ _ _ _ (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_pos.mpr hc) (inv_pos.mpr hd)

namespace Diag
lemma flat (p : Diag a b c d) : vol a b d c = 0 := by
  obtain ⟨α,β,γ,δ,_,_,hγ,_,eq⟩ := p
  have s := congrArg (plane a b d) eq
  simp only [map_add,map_smul,smul_eq_mul,p₁,p₂,p₃,mul_zero,zero_add] at s
  exact (mul_eq_zero.mp s).resolve_left hγ.ne'

lemma rot (p : Diag a b c d) : Diag b c d a := by
  obtain ⟨α,β,γ,δ,A,B,C,D,eq⟩ := p
  exact ⟨β,γ,δ,α,B,C,D,A,eq.symm.trans (add_comm _ _)⟩
lemma flip (p : Diag a b c d) : Diag a d c b := by
  obtain ⟨α,β,γ,δ,A,B,C,D,eq⟩ := p
  exact ⟨α,δ,γ,β,A,D,C,B,eq.trans (add_comm _ _)⟩
lemma unit (eq : a+c=b+d) : Diag a b c d :=
  ⟨1,1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,zero_lt_one,by simpa using eq⟩

lemma rescale (p : Diag a b c d) {s t u v : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    Diag (s • a) (t • b) (u • c) (v • d) := by
  obtain ⟨α,β,γ,δ,A,B,C,D,eq⟩ := p
  refine ⟨α/s,β/t,γ/u,δ/v,div_pos A hs,div_pos B ht,div_pos C hu,div_pos D hv,?_⟩
  rw [smul_smul,smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ ht.ne',
    div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ hv.ne',eq]

lemma map (p : Diag a b c d) (L : H →ₗ[ℝ] H) : Diag (L a) (L b) (L c) (L d) := by
  obtain ⟨α,β,γ,δ,A,B,C,D,eq⟩ := p
  exact ⟨α,β,γ,δ,A,B,C,D,by simpa only [map_add,map_smul] using congrArg L eq⟩

lemma dropped (p : Diag a b c d)
    (ha : 0 < a 3) (hb : 0 < b 3) (hc : 0 < c 3) (hd : 0 < d 3) :
    Diag (hom (dropH a)) (hom (dropH b)) (hom (dropH c)) (hom (dropH d)) := by
  rw [hom_drop ha,hom_drop hb,hom_drop hc,hom_drop hd]
  exact p.rescale (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_pos.mpr hc) (inv_pos.mpr hd)

lemma along (p : Diag a b c d) (l : H →ₗ[ℝ] ℝ) (z : l a = 0) (w : l b = 0) :
    sgn (l c) = sgn (l d) := by
  obtain ⟨α,β,γ,δ,_,_,C,D,eq⟩ := p
  have s := congrArg l eq
  simp only [map_add,map_smul,smul_eq_mul,z,w,mul_zero,zero_add] at s
  simpa only [sgn_mul,sgn_pos C,sgn_pos D,one_mul] using congrArg sgn s

lemma last (p : Diag a b c d) (x : H) : sgn (vol a b x c) = sgn (vol a b x d) :=
  p.along (plane a b x) (p₁ _ _ _) (p₂ _ _ _)
lemma third (p : Diag a b c d) (x : H) : sgn (vol a b c x) = sgn (vol a b d x) := by
  rw [swap₃,swap₃ a b d,sgn_minus,sgn_minus,p.last]

lemma next (p : Diag a b c d) (x : H) : sgn (vol b c a x) = sgn (vol a b d x) := by
  rw [swap₁,swap₂ c b,swap₁ c a,swap₂ a c,_root_.neg_neg,_root_.neg_neg,p.third]

lemma travel (p : Diag a b c d) (q : Diag a b e f) :
    sgn (vol b a c e) = -sgn (vol a b d f) := by
  rw [swap₁,sgn_minus,q.last,p.third]

lemma pos (p : Diag a b c d) (l : H →ₗ[ℝ] ℝ) (z : l a = 0) (w : l b = 0) (j : 0 < l d) :
    0 < l c := by
  have s := p.along l z w
  rw [sgn_pos j] at s
  by_contra! n
  unfold sgn at s
  rw [if_neg (not_lt.mpr n)] at s
  split at s <;> norm_num at s
end Diag

end
end HexMesh.Cone.Collar
