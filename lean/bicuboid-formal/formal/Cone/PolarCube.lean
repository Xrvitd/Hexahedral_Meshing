import Cone.Order

/-! A biquadratic Bernstein test, applied to the determinant in each of the
three reference coordinates. The middle coefficient below is twice the
normalized coefficient, so none of the sign checks needs division. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def pick (k : Axis) (f : Bool → Bool → ℝ) :=
  ![f false false, f false true + f true false, f true true] k

def lin (x : ℝ) (g : Bool → ℝ) := (1-x)*g false+x*g true

def pair (x : ℝ) (g : Bool → Bool → ℝ) := lin x (fun a => lin x (g a))

lemma inter (x y : ℝ) (f : Bool → Bool → ℝ) :
    lin x (fun i => lin y (f i)) = lin y (fun j => lin x (fun i => f i j)) := by
  unfold lin; ring

lemma through_pair (x : ℝ) (k : Axis) (f : Bool → Bool → Bool → Bool → ℝ) :
    pick k (fun a b => pair x (f a b)) =
      pair x (fun i j => pick k (fun a b => f a b i j)) := by
  fin_cases k <;> simp [pick,pair,lin]
  ring

lemma pair_pos {x r : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (f : Bool → Bool → ℝ)
    (h : ∀ k, 0 < r * pick k f) : 0 < r * pair x f := by
  have eq : r * pair x f = (1-x)^2 * (r * pick 0 f) +
      x*(1-x) * (r * pick 1 f) + x^2 * (r * pick 2 f) := by
    simp [pick,pair,lin];ring
  rw [eq]
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  have a := h 0
  have b := h 1
  have c := h 2
  rcases h0.eq_or_lt with t|t
  · subst x; simpa using a
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

abbrev Tensor := Bool → Bool → Bool → Bool → Bool → Bool → ℝ

def coefficient (F : Tensor) (i j k : Axis) :=
  pick k (fun c f => pick j (fun a e => pick i (fun b d => F b d a e c f)))

def evaluate (F : Tensor) (x y z : ℝ) :=
  pair x (fun b d => pair y (fun a e => pair z (fun c f => F b d a e c f)))

lemma all_pos {F : Tensor} {x y z r : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i j k, 0 < r * coefficient F i j k) : 0 < r * evaluate F x y z := by
  apply pair_pos hx
  intro i
  rw [through_pair]
  apply pair_pos hy
  intro j
  simp_rw [through_pair]
  apply pair_pos hz
  exact hp i j

def blend (x : ℝ) (g : Bool → Space) : Space :=
  (1-x) • g false + x • g true

def triple (a b c : Space) :=
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

lemma left (x : ℝ) (a : Bool → Space) (b c : Space) :
    triple (blend x a) b c = lin x (fun i => triple (a i) b c) := by
  simp [triple,blend,lin];ring
lemma middle (x : ℝ) (b : Bool → Space) (a c : Space) :
    triple a (blend x b) c = lin x (fun i => triple a (b i) c) := by
  simp [triple,blend,lin];ring
lemma right (x : ℝ) (c : Bool → Space) (a b : Space) :
    triple a b (blend x c) = lin x (fun i => triple a b (c i)) := by
  simp [triple,blend,lin];ring

variable (v : Corner → Space)
def dx (a c : Bool) := v (true,a,c) - v (false,a,c)
def dy (b f : Bool) := v (b,true,f) - v (b,false,f)
def dz (d e : Bool) := v (d,e,true) - v (d,e,false)

def edges : Tensor := fun b d a e c f => triple (dx v e f) (dy v b c) (dz v d a)
def jacobian (x y z : ℝ) :=
  triple (blend y (fun a => blend z (dx v a)))
         (blend x (fun b => blend z (dy v b)))
         (blend x (fun d => blend y (dz v d)))

lemma expansion (x y z : ℝ) : jacobian v x y z = evaluate (edges v) x y z := by
  unfold jacobian
  simp_rw [middle,right,left]
  simp_rw [inter z x, inter z y]
  rfl

end
end HexMesh.Cone.Trilinear

