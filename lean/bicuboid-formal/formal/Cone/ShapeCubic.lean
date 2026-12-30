import Cone.ShapeAdj

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

/-- Product of the trilinear and triquadratic envelopes. There are
64 coefficients, each a sum of at most eight terms. -/
abbrev Idx := Fin 4
abbrev Row := Bool → Axis → ℝ
abbrev Stack := Bool → Axis → Bool → Axis → Bool → Axis → ℝ

def at3 (x : ℝ) (f : Row) := lin x (fun i => pol x (f i))
def pick3 (k : Idx) (f : Row) :=
  ![f false 0,f false 1 + f true 0,f false 2 + f true 1,f true 2] k

lemma pull3 (x : ℝ) (k : Idx) (f : Bool → Axis → Row) :
    pick3 k (fun a b => at3 x (f a b)) =
      at3 x (fun i j => pick3 k (fun a b => f a b i j)) := by
  fin_cases k <;> simp [pick3,at3,pol,lin]
  all_goals ring

lemma pos3 {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (f : Row)
    (h : ∀ k, 0 < pick3 k f) : 0 < at3 x f := by
  have q : at3 x f = (1-x)^3*pick3 0 f + x*(1-x)^2*pick3 1 f +
    x^2*(1-x)*pick3 2 f + x^3*pick3 3 f := by
    simp [pick3,at3,lin,pol];ring
  rw [q]
  have a := hx.1
  have b := sub_nonneg.mpr hx.2
  have u := h 0
  have v := h 1
  have s := h 2
  have t := h 3
  rcases a.eq_or_lt with a|a
  · subst x;simpa using u
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

def value3 (x y z : ℝ) (F : Stack) :=
  at3 x (fun i a => at3 y (fun j b => at3 z (F i a j b)))
def coeff3 (F : Stack) (u v w : Idx) :=
  pick3 w (fun k c => pick3 v (fun j b => pick3 u (fun i a => F i a j b k c)))

theorem positive {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) {F : Stack} (h : ∀ u v w, 0 < coeff3 F u v w) :
    0 < value3 x y z F := by
  apply pos3 hx
  intro i
  rw [pull3]
  apply pos3 hy
  intro j
  simp_rw [pull3]
  apply pos3 hz
  exact h i j

def slack (r : ℝ) (a : Cub) (b d : Sqr) : Stack :=
  fun i u j v k w => r*d u v w - a i j k*b u v w

lemma separate (x r : ℝ) (a : Bool → ℝ) (b d : Axis → ℝ) :
    at3 x (fun i u => r*d u-a i*b u) = r*pol x d - lin x a * pol x b := by
  simp only [at3,pol,lin];ring

lemma value_slack (x y z r : ℝ) (a : Cub) (b d : Sqr) :
    value3 x y z (slack r a b d) = r*eval x y z d-cornerEval x y z a*eval x y z b := by
  unfold value3 slack
  simp_rw [separate]
  rfl

end
end HexMesh.Cone.Trilinear.Shape

