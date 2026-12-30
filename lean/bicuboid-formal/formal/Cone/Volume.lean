import Cone.MeshChange
import Mathlib.LinearAlgebra.Determinant

/-! Oriented homogeneous volume and a sign convention independent of the chart. -/
namespace HexMesh.Cone
noncomputable section

def sgn (t : ℝ) : ℤ := if 0 < t then 1 else if t < 0 then -1 else 0
lemma sgn_pos {t : ℝ} (h : 0 < t) : sgn t = 1 := by simp [sgn,h]
lemma sgn_neg {t : ℝ} (h : t < 0) : sgn t = -1 := by simp [sgn,h,not_lt.mpr h.le]
@[simp] lemma sgn_zero : sgn 0 = 0 := by simp [sgn]
@[simp] lemma sgn_minus (t : ℝ) : sgn (-t) = -sgn t := by
  rcases lt_trichotomy t 0 with a|a|a
  · rw [sgn_neg a,sgn_pos (neg_pos.mpr a)]; norm_num
  · simp [a]
  · rw [sgn_pos a,sgn_neg (neg_neg_of_pos a)]
lemma sgn_mul (s t : ℝ) : sgn (s*t) = sgn s * sgn t := by
  rcases lt_trichotomy s 0 with a|a|a <;> rcases lt_trichotomy t 0 with b|b|b
  all_goals first
    | rw [sgn_neg a,sgn_neg b,sgn_pos (mul_pos_of_neg_of_neg a b)]; norm_num
    | rw [sgn_pos a,sgn_pos b,sgn_pos (mul_pos a b)]; norm_num
    | rw [sgn_pos a,sgn_neg b,sgn_neg (mul_neg_of_pos_of_neg a b)]; norm_num
    | rw [sgn_neg a,sgn_pos b,sgn_neg (mul_neg_of_neg_of_pos a b)]; norm_num
    | simp [a,b]
lemma sgn_sq {s : ℝ} (h : s ≠ 0) : sgn s * sgn s = 1 := by
  rw [←sgn_mul,sgn_pos (mul_self_pos.mpr h)]
lemma sgn_ne {s : ℝ} (h : s ≠ 0) : sgn s ≠ 0 :=
  left_ne_zero_of_mul (by rw [sgn_sq h]; exact one_ne_zero)
lemma sgn_cases {s : ℝ} (h : s ≠ 0) : sgn s = 1 ∨ sgn s = -1 :=
  h.lt_or_gt.elim (fun a => .inr (sgn_neg a)) (fun a => .inl (sgn_pos a))

def asRow (a : H) : Form := ⟨a 0,a 1,a 2,a 3⟩
def vol (a b c d : H) := -four (asRow a) (asRow b) (asRow c) (asRow d)
def diffPt (a b : Space) : Form := ⟨b 0-a 0,b 1-a 1,b 2-a 2,0⟩

lemma vol_hom (a b c d : Space) :
    vol (hom a) (hom b) (hom c) (hom d) = det3 (diffPt a b) (diffPt a c) (diffPt a d) := by
  simp [vol,asRow,four,det3,diffPt,hom]
  ring

set_option maxHeartbeats 1500000 in
lemma vol_det (a b c d : H) :
    vol a b c d = -(Pi.basisFun ℝ (Fin 4)).det ![a,b,c,d] := by
  rw [Pi.basisFun_det_apply,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix_apply,vol,asRow,four,det3,Fin.succAbove]
  ring

lemma vol_linear (L : H →ₗ[ℝ] H) (a b c d : H) :
    vol (L a) (L b) (L c) (L d) = LinearMap.det L * vol a b c d := by
  rw [vol_det,vol_det,show ![L a,L b,L c,L d] = L ∘ ![a,b,c,d] from by funext i; fin_cases i <;> rfl,
    Module.Basis.det_comp,mul_neg]

lemma vol_scale (a b c d : H) (s t u v : ℝ) :
    vol (s • a) (t • b) (u • c) (v • d) = s*t*u*v*vol a b c d := by
  simp only [vol,asRow,four,det3,Pi.smul_apply,smul_eq_mul]
  ring

lemma vol_sgn (a b c d : H) {s t u v : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    sgn (vol (s • a) (t • b) (u • c) (v • d)) = sgn (vol a b c d) := by
  rw [vol_scale,sgn_mul,sgn_pos (by positivity : 0 < s*t*u*v),one_mul]

def chirality (L : Chart) := sgn (LinearMap.det L.toLinearMap)
lemma chart_ne (L : Chart) : LinearMap.det L.toLinearMap ≠ 0 := by
  rw [←LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
  exact (L.isUnit_det _ _).ne_zero

lemma vol_act (L : Chart) {a b c d : Space}
    (ha : a ∈ Proj.good L) (hb : b ∈ Proj.good L)
    (hc : c ∈ Proj.good L) (hd : d ∈ Proj.good L) :
    sgn (vol (hom (Proj.act L a)) (hom (Proj.act L b)) (hom (Proj.act L c)) (hom (Proj.act L d))) =
      chirality L * sgn (vol (hom a) (hom b) (hom c) (hom d)) := by
  unfold Proj.act
  rw [hom_drop (show 0 < L (hom a) 3 from ha), hom_drop (show 0 < L (hom b) 3 from hb),
    hom_drop (show 0 < L (hom c) 3 from hc),hom_drop (show 0 < L (hom d) 3 from hd),
    vol_sgn _ _ _ _ (inv_pos.mpr (show 0 < L (hom a) 3 from ha)) (inv_pos.mpr (show 0 < L (hom b) 3 from hb)) (inv_pos.mpr (show 0 < L (hom c) 3 from hc)) (inv_pos.mpr (show 0 < L (hom d) 3 from hd))]
  change sgn (vol (L.toLinearMap _) (L.toLinearMap _) (L.toLinearMap _) (L.toLinearMap _)) = _
  rw [vol_linear,sgn_mul]; rfl
end
end HexMesh.Cone
