import Cone.ColumnProduct

/-! A computable strict lower bound for the signed scaled Jacobian.
There are 12 length bounds and 27 coefficient comparisons. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def residual (F G : Tensor) (q : ℝ) : Tensor :=
  fun b d a e c f => F b d a e c f - q * G b d a e c f

lemma coeff_res (F G : Tensor) (q : ℝ) (i j k : Axis) :
    coefficient (residual F G q) i j k = coefficient F i j k - q * coefficient G i j k := by
  have split (r : Axis) (a b : Heights) : pick r (fun s t => a s t-q*b s t) =
      pick r a - q * pick r b := by
    fin_cases r <;> simp [pick]
    ring
  unfold coefficient residual
  simp_rw [split]

lemma eval_res (F G : Tensor) (q x y z : ℝ) :
    evaluate (residual F G q) x y z = evaluate F x y z - q * evaluate G x y z := by
  have split (r : ℝ) (a b : Heights) : pair r (fun s t => a s t-q*b s t) =
      pair r a - q * pair r b := by
    simp only [pair,lin];ring
  unfold evaluate residual
  simp_rw [split]

lemma norm_factors {a b c : Space} (h : 0 < triple a b c) :
    0 < euclid a * euclid b * euclid c := by
  have vanish (v : Space) (hh : ¬ 0 < euclid v) : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    have e := le_antisymm (le_of_not_gt hh) (euclid_nn v)
    have t := euclid_sq v
    rw [e] at t
    exact ⟨by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)],
      by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)],
      by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]⟩
  have ha : 0 < euclid a := by
    by_contra n
    obtain ⟨u,v,w⟩ := vanish _ n
    simp [triple,u,v,w] at h
  have hb : 0 < euclid b := by
    by_contra n
    obtain ⟨u,v,w⟩ := vanish _ n
    simp [triple,u,v,w] at h
  have hc : 0 < euclid c := by
    by_contra n
    obtain ⟨u,v,w⟩ := vanish _ n
    simp [triple,u,v,w] at h
  exact mul_pos (mul_pos ha hb) hc

def scaled (v : Corner → Space) (x y z : ℝ) :=
  jacobian v x y z / columnProduct v x y z

theorem scaled_bound {v : Corner → Space} {q : ℝ} (hq : 0 ≤ q)
    {A B C : Heights} (a : ∀ i j, euclid (dx v i j) ≤ A i j)
    (b : ∀ i j, euclid (dy v i j) ≤ B i j) (c : ∀ i j, euclid (dz v i j) ≤ C i j)
    (h : ∀ i j k, q * coefficient (heights A B C) i j k < coefficient (edges v) i j k)
    {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) : q < scaled v x y z := by
  have p : 0 < (1:ℝ) * evaluate (residual (edges v) (heights A B C) q) x y z := by
    apply all_pos hx hy hz
    intro i j k
    rw [one_mul,coeff_res]
    exact sub_pos.mpr (h i j k)
  rw [one_mul,eval_res,← expansion] at p
  have m := (mul_le_mul_of_nonneg_left (product_le hx hy hz a b c) hq).trans_lt (sub_pos.mp p)
  have n : 0 ≤ columnProduct v x y z :=
    mul_nonneg (mul_nonneg (euclid_nn _) (euclid_nn _)) (euclid_nn _)
  have j : 0 < jacobian v x y z := (mul_nonneg hq n).trans_lt m
  exact (lt_div_iff₀ (norm_factors j)).mpr m

end
end HexMesh.Cone.Trilinear

#print axioms HexMesh.Cone.Trilinear.scaled_bound
