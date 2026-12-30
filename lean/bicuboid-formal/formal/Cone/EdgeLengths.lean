import Cone.PolarCube
import Mathlib.Data.Real.Sqrt

/-! Euclidean lengths in physical coordinates. The sup norm of the raw
Pi type would give a different metric. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def euclid (a : Space) := Real.sqrt (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)

lemma euclid_nn (a : Space) : 0 ≤ euclid a := Real.sqrt_nonneg _

lemma euclid_sq (a : Space) : euclid a ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma inner_le (a b : Space) :
    a 0*b 0 + a 1*b 1 + a 2*b 2 ≤ euclid a * euclid b := by
  have n := mul_nonneg (euclid_nn a) (euclid_nn b)
  have sq : (a 0*b 0 + a 1*b 1 + a 2*b 2)^2 ≤ (euclid a * euclid b)^2 := by
    rw [mul_pow,euclid_sq,euclid_sq]
    nlinarith only [sq_nonneg (a 0*b 1-a 1*b 0),sq_nonneg (a 0*b 2-a 2*b 0),
      sq_nonneg (a 1*b 2-a 2*b 1)]
  nlinarith only [n,sq]

lemma euclid_blend {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (a : Bool → Space) :
    euclid (blend x a) ≤ lin x (fun i => euclid (a i)) := by
  have h₀ := h.1
  have h₁ := sub_nonneg.mpr h.2
  have hx : 0 ≤ lin x (fun i => euclid (a i)) :=
    add_nonneg (mul_nonneg h₁ (euclid_nn _)) (mul_nonneg h₀ (euclid_nn _))
  change Real.sqrt _ ≤ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨hx,?_⟩
  simp only [blend,lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have t := mul_le_mul_of_nonneg_left (inner_le (a false) (a true))
    (show 0 ≤ 2*(1-x)*x by positivity)
  nlinarith only [t,
      congrArg (fun w => (1-x)^2*w) (euclid_sq (a false)),
      congrArg (fun w => x^2*w) (euclid_sq (a true))]

lemma lin_le {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) {f g : Bool → ℝ}
    (p : ∀ i, f i ≤ g i) : lin x f ≤ lin x g :=
  add_le_add (mul_le_mul_of_nonneg_left (p false) (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left (p true) h.1)

abbrev Heights := Bool → Bool → ℝ

def interp (s t : ℝ) (f : Heights) := lin s (fun i => lin t (f i))

lemma majorize {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {f : Bool → Bool → Space} {g : Heights} (h : ∀ i j, euclid (f i j) ≤ g i j) :
    euclid (blend s (fun i => blend t (f i))) ≤ interp s t g := by
  apply (euclid_blend hs _).trans
  exact lin_le hs (fun i => (euclid_blend ht _).trans (lin_le ht (h i)))

end
end HexMesh.Cone.Trilinear

