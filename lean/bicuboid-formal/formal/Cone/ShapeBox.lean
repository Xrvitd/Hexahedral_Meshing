import Cone.ShapeBound

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

/-- Edge lengths L,1,1. A scaled Jacobian of one does not control
stretching, even for affine elements with perfectly straight edges. -/
def brick (L : ℝ) (c : Corner) : Space :=
  ![if c.1 then L else 0,if c.2.1 then 1 else 0,if c.2.2 then 1 else 0]
def standard (L : ℝ) : Cols := ⟨![L,0,0],![0,1,0],![0,0,1]⟩

lemma brick_gradient (L x y z : ℝ) :
    gradient (brick L) x y z = standard L := by
  have a (u v : Bool) : dx (brick L) u v = ![L,0,0] := by
    funext i;fin_cases i <;> simp [dx,brick]
  have b (u v : Bool) : dy (brick L) u v = ![0,1,0] := by
    funext i;fin_cases i <;> simp [dy,brick]
  have c (u v : Bool) : dz (brick L) u v = ![0,0,1] := by
    funext i;fin_cases i <;> simp [dz,brick]
  have g (t : ℝ) (v : Space) : blend t (fun _ => v) = v := by
    unfold blend;rw [←add_smul,sub_add_cancel,one_smul]
  simp only [gradient,standard,show dx (brick L)=(fun u v => ![L,0,0]) from funext fun i => funext (a i),
    show dy (brick L)=(fun u v => ![0,1,0]) from funext fun i => funext (b i),
    show dz (brick L)=(fun u v => ![0,0,1]) from funext fun i => funext (c i),g]

lemma brick_det (L x y z : ℝ) : jacobian (brick L) x y z = L := by
  rw [←volume_gradient,brick_gradient]
  simp [Cols.volume,triple,standard]

lemma full_angle {L : ℝ} (h : 0 < L) (x y z : ℝ) : scaled (brick L) x y z = 1 := by
  have eq : columnProduct (brick L) x y z =
      euclid (standard L).a * euclid (standard L).b * euclid (standard L).c := by
    rw [←brick_gradient L x y z]
    rfl
  rw [scaled,brick_det,eq]
  simp [euclid,standard,Real.sqrt_sq h.le,h.ne']

theorem exact_shape {L : ℝ} (h : 0 < L) (x y z : ℝ) :
    kappa (brick L) x y z ^ 2 = 1+2*(L^2-1)^2/(9*L^2) := by
  unfold kappa
  rw [brick_gradient,Cols.condition,div_pow,mul_pow,Cols.fro_sq,Cols.fro_sq]
  have w : (standard L).volume = L := by simp [standard,Cols.volume,triple]
  rw [w,abs_of_pos h]
  simp [standard,Cols.pairing,Cols.co,dot,cross]
  field_simp
  ring

lemma cube (x y z : ℝ) : kappa (brick 1) x y z = 1 := by
  have u := exact_shape (L:=1) zero_lt_one x y z
  norm_num at u
  have b : 1 ≤ kappa (brick 1) x y z :=
    Cols.at_least_one (by rw [volume_gradient,brick_det];exact zero_lt_one)
  exact u.resolve_right (by linarith)

theorem no_angle_control (K : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y z, scaled (brick L) x y z=1 ∧ K < kappa (brick L) x y z := by
  let L := 3*|K| + 3
  have hl : 0 < L := by unfold L;positivity
  have big : 9*K^2 < 2*L^2 := by
    have t := sq_abs K
    unfold L
    nlinarith [abs_nonneg K,sq_nonneg K]
  refine ⟨L,hl,fun x y z => ⟨full_angle hl x y z,?_⟩⟩
  have a : K^2 < kappa (brick L) x y z ^ 2 := by
    rw [exact_shape hl]
    field_simp
    nlinarith only [mul_lt_mul_of_pos_left big (pow_pos hl 2),hl,pow_pos hl 2]
  have b : 1 ≤ kappa (brick L) x y z :=
    Cols.at_least_one (by rw [volume_gradient,brick_det];exact hl)
  nlinarith

end
end HexMesh.Cone.Trilinear.Shape

