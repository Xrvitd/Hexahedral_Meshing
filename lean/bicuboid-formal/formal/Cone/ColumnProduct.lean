import Cone.EdgeLengths

/-! A single degree-(2,2,2) polynomial majorizes the product of the
three Euclidean column lengths everywhere on the closed cube. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def heights (A B C : Heights) : Tensor := fun b d a e c f => A e f * B b c * C d a

lemma factors (x y z : ℝ) (A B C : Heights) :
    interp y z A * interp x z B * interp x y C = evaluate (heights A B C) x y z := by
  have mid (x u w : ℝ) (f : Bool → ℝ) :
      u * lin x f * w = lin x (fun i => u * f i * w) := by
    simp [lin];ring
  have first (x u w : ℝ) (f : Bool → ℝ) :
      lin x f * u * w = lin x (fun i => f i * u * w) := by
    simp [lin];ring
  have last (x u w : ℝ) (f : Bool → ℝ) :
      u * w * lin x f = lin x (fun i => u * w * f i) := by
    simp [lin];ring
  unfold interp
  simp_rw [mid,last,first]
  simp_rw [inter z x, inter z y]
  rfl

def columnProduct (v : Corner → Space) (x y z : ℝ) :=
  euclid (blend y (fun a => blend z (dx v a))) *
  euclid (blend x (fun b => blend z (dy v b))) *
  euclid (blend x (fun d => blend y (dz v d)))

theorem product_le {v : Corner → Space} {x y z : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {A B C : Heights} (a : ∀ i j, euclid (dx v i j) ≤ A i j)
    (b : ∀ i j, euclid (dy v i j) ≤ B i j) (c : ∀ i j, euclid (dz v i j) ≤ C i j) :
    columnProduct v x y z ≤ evaluate (heights A B C) x y z := by
  rw [← factors]
  have sa := majorize hy hz a
  have sb := majorize hx hz b
  have sc := majorize hx hy c
  have ap := (euclid_nn _).trans sa
  have bp := (euclid_nn _).trans sb
  exact mul_le_mul (mul_le_mul sa sb (euclid_nn _) ap) sc (euclid_nn _) (mul_nonneg ap bp)

end
end HexMesh.Cone.Trilinear

