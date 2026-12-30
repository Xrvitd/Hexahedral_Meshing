import Cone.ShapeCubic

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

def check (v : Corner → Space) (r : ℝ) (a : Cub) (b : Sqr) :=
  ∀ i j k, 0 < coeff3 (slack (3*r) a b (coeffs (edges v))) i j k

/-- A finite sufficient test for a strict upper bound on the full
closed reference cube. Only 8+27 square roots need upper enclosures. -/
theorem certified {v : Corner → Space} {x y z r : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {a : Cub} {b : Sqr} (ha : ∀ i j k, (atCorner v i j k).fro ≤ a i j k)
    (hb : ∀ i j k, (cofCoeff v i j k).fro ≤ b i j k)
    (hr : 0 < r) (h : check v r a b) :
    0 < jacobian v x y z ∧ 1 ≤ kappa v x y z ∧ kappa v x y z < r := by
  have p := positive hx hy hz h
  rw [value_slack,←poly,←expansion] at p
  obtain ⟨a1,b1⟩ := columns hx hy hz ha hb
  have major := mul_le_mul a1 b1 (Cols.fro_nn _) ((Cols.fro_nn _).trans a1)
  have u := major.trans_lt (sub_pos.mp p)
  have t : 0 < jacobian v x y z := pos_of_mul_pos_right
    ((mul_nonneg (Cols.fro_nn _) (Cols.fro_nn _)).trans_lt u) (by positivity)
  refine ⟨t,Cols.at_least_one t,?_⟩
  unfold kappa Cols.condition
  rw [volume_gradient,abs_of_pos t]
  exact (div_lt_iff₀ (by positivity : 0 < 3*jacobian v x y z)).mpr (by linarith only [u])

/-- Multiply the three physical columns by any common positive
scale, as done when clearing denominators in the checker. -/
def resize (v : Corner → Space) (d : ℝ) := fun c => d • v c

lemma scale_gradient (v : Corner → Space) (x y z d : ℝ) :
    gradient (resize v d) x y z =
      ⟨d • (gradient v x y z).a,d • (gradient v x y z).b,d • (gradient v x y z).c⟩ := by
  simp only [gradient,resize,dx,dy,dz,blend,←smul_sub]
  simp only [smul_add,smul_smul]
  congr 1 <;> funext i <;> simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;> ring

lemma preserve (v : Corner → Space) (x y z : ℝ) {d : ℝ} (hd : 0 < d) :
    kappa (resize v d) x y z = kappa v x y z := by
  unfold kappa
  rw [scale_gradient]
  generalize gradient v x y z = p
  let q : Cols := ⟨d • p.a,d • p.b,d • p.c⟩
  have a : q.fro = d*p.fro := by
    apply (sq_eq_sq₀ q.fro_nn (mul_nonneg hd.le p.fro_nn)).mp
    rw [mul_pow,Cols.fro_sq,Cols.fro_sq]
    simp only [q,Cols.pairing,dot,Pi.smul_apply,smul_eq_mul];ring
  have b : q.co.fro = d^2*p.co.fro := by
    apply (sq_eq_sq₀ q.co.fro_nn (mul_nonneg (sq_nonneg _) p.co.fro_nn)).mp
    rw [mul_pow,Cols.fro_sq,Cols.fro_sq]
    simp [q,Cols.pairing,dot,Cols.co,cross];ring
  have c : q.volume = d^3*p.volume := by
    simp [q,Cols.volume,triple];ring
  change q.fro*q.co.fro/(3*|q.volume|)=_
  rw [a,b,c,abs_mul,abs_of_pos (pow_pos hd 3)]
  rw [show d*p.fro*(d^2*p.co.fro) = d^3*(p.fro*p.co.fro) by ring,
    show 3*(d^3*|p.volume|) = d^3*(3*|p.volume|) by ring]
  exact mul_div_mul_left _ _ (pow_pos hd 3).ne'

end
end HexMesh.Cone.Trilinear.Shape

