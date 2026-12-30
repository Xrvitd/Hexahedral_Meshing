import Cone.ShapeColumns

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

/- We use unnormalized Bernstein coefficients: the inner coefficient
in one quadratic axis already includes the factor two. -/
abbrev Cub := Bool → Bool → Bool → ℝ
abbrev Sqr := Axis → Axis → Axis → ℝ
def cornerEval (x y z : ℝ) (u : Cub) :=
  lin x (fun i => lin y (fun j => lin z (u i j)))
def pol (x : ℝ) (u : Axis → ℝ) :=
  (1-x)^2*u 0 + x*(1-x)*u 1 + x^2*u 2
def eval (x y z : ℝ) (u : Sqr) :=
  pol x (fun i => pol y (fun j => pol z (u i j)))

def coeffs (t : Tensor) : Sqr := coefficient t
lemma pol_pair (x : ℝ) (u : Heights) : pair x u = pol x (fun i => pick i u) := by
  simp [pair,pol,lin,pick]; ring

lemma poly (x y z : ℝ) (t : Tensor) :
    evaluate t x y z = eval x y z (coeffs t) := by
  unfold evaluate
  rw [pol_pair]
  simp_rw [through_pair]
  simp_rw [pol_pair y,through_pair]
  simp_rw [pol_pair z]
  rfl

variable {x y z : ℝ}
lemma pol_le (h : x ∈ Set.Icc (0:ℝ) 1) {f g : Axis → ℝ} (a : ∀ i, f i ≤ g i) :
    pol x f ≤ pol x g :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left (a 0) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (a 1) (mul_nonneg h.1 (sub_nonneg.mpr h.2))))
    (mul_le_mul_of_nonneg_left (a 2) (sq_nonneg _))

lemma pol_scale (x r : ℝ) (f : Axis → ℝ) :
    pol x (fun i => r*f i) = r*pol x f := by unfold pol;ring
lemma lin_scale (x r : ℝ) (f : Bool → ℝ) :
    lin x (fun i => r*f i) = r*lin x f := by unfold lin;ring

lemma high_sqr (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) {a b : Sqr} {r : ℝ} (h : ∀ i j k, a i j k ≤ r*b i j k) :
    eval x y z a ≤ r*eval x y z b := by
  unfold eval
  simp_rw [←pol_scale]
  exact pol_le hx fun i => pol_le hy fun j => pol_le hz (h i j)

lemma high_cub (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) {a b : Cub} {r : ℝ} (h : ∀ i j k, a i j k ≤ r*b i j k) :
    cornerEval x y z a ≤ r*cornerEval x y z b := by
  unfold cornerEval
  simp_rw [←lin_scale]
  exact lin_le hx fun i => lin_le hy fun j => lin_le hz (h i j)

lemma eval_nn (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) {a : Sqr} (h : ∀ i j k, 0 ≤ a i j k) :
    0 ≤ eval x y z a := by
  have u := high_sqr hx hy hz (a:=fun _ _ _ => 0) (b:=a) (r:=1)
    (fun i j k => by simpa using h i j k)
  simpa [eval,pol] using u
lemma corner_nn (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) {a : Cub} (h : ∀ i j k, 0 ≤ a i j k) :
    0 ≤ cornerEval x y z a := by
  have u := high_cub hx hy hz (a:=fun _ _ _ => 0) (b:=a) (r:=1)
    (fun i j k => by simpa using h i j k)
  simpa [cornerEval,lin] using u

lemma boundSelf (p : Cols) {r : ℝ} (hr : 0 ≤ r) (h : p.pairing p ≤ p.fro*r) :
    p.fro ≤ r := by
  rcases p.fro_nn.eq_or_lt with a|a
  · rwa [←a]
  rw [←p.fro_sq,sq] at h
  exact le_of_mul_le_mul_left h a

end
end HexMesh.Cone.Trilinear.Shape

