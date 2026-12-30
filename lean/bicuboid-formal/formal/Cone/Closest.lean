import Cone.SecantWalk

/-! A nearest point argument with exact axis increments.
No inverse function theorem, derivatives or triangulation are required. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open Set
abbrev unitBox := Icc (0:ℝ) 1

def sqd (p : Space) := p 0^2 + p 1^2 + p 2^2
def prod3 (p q : Space) := p 0*q 0 + p 1*q 1 + p 2*q 2

lemma sqd_nonneg (p : Space) : 0 ≤ sqd p := by unfold sqd; positivity

lemma sqd_zero {p : Space} (h : sqd p ≤ 0) : p = 0 := by
  unfold sqd at h
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]

lemma cramer {a b c : Space} (h : triple a b c ≠ 0) (d : Space) :
    ∃ i j k : ℝ, d = i • a + j • b + k • c := by
  refine ⟨triple d b c / triple a b c,triple a d c / triple a b c,
    triple a b d / triple a b c,?_⟩
  funext u
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  field_simp
  fin_cases u <;> simp [triple] <;> ring

lemma shrink {p v : Space} (h : 0 < prod3 p v) {m : ℝ} (hm : 0 < m) :
    ∃ t : ℝ, 0 < t ∧ t ≤ m ∧ sqd (p - t • v) < sqd p := by
  have n := sqd_nonneg v
  have d : 0 < sqd v + 1 := by linarith
  let t := min m (prod3 p v / (sqd v + 1))
  have ht : 0 < t := lt_min hm (div_pos h d)
  have o : t * (sqd v + 1) ≤ prod3 p v := (le_div_iff₀ d).mp (min_le_right _ _)
  have z : t * sqd v < 2 * prod3 p v := by linarith
  refine ⟨t,ht,min_le_left _ _,?_⟩
  have eq : sqd (p - t • v) = sqd p - t*(2 * prod3 p v - t * sqd v) := by
    simp [sqd,prod3];ring
  rw [eq]
  exact sub_lt_self _ (mul_pos ht (sub_pos.mpr z))

def feasible (x i : ℝ) : Prop := (x = 0 → 0 ≤ i) ∧ (x = 1 → i ≤ 0)

lemma small_step {x i : ℝ} (hx : x ∈ unitBox) (h : feasible x i) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t → t ≤ m → x + t*i ∈ unitBox := by
  rcases lt_trichotomy 0 i with p|q|n
  · have u : x < 1 := hx.2.lt_of_ne (fun e => (not_le.mpr p) (h.2 e))
    refine ⟨(1-x)/i,div_pos (sub_pos.mpr u) p,?_⟩
    intro t ht t1
    exact ⟨add_nonneg hx.1 (mul_pos ht p).le,by linarith [(le_div_iff₀ p).mp t1]⟩
  · exact ⟨1,one_pos,by intros;simpa [←q] using hx⟩
  have u : 0 < x := hx.1.lt_of_ne (fun e => (not_le.mpr n) (h.1 e.symm))
  refine ⟨x/(-i),div_pos u (neg_pos.mpr n),?_⟩
  intro t ht t1
  exact ⟨by linarith [(le_div_iff₀ (neg_pos.mpr n)).mp t1],
    (add_le_of_nonpos_right (mul_neg_of_pos_of_neg ht n).le).trans hx.2⟩

lemma optimal_axis {p v : Space} {x i : ℝ} (hx : x ∈ unitBox) (h : feasible x i)
    (opt : ∀ t : ℝ, x+t ∈ unitBox → sqd p ≤ sqd (p - t • v)) :
    prod3 p (i • v) ≤ 0 := by
  by_contra! e
  obtain ⟨m,hm,k⟩ := small_step hx h
  obtain ⟨t,u,z,w⟩ := shrink e hm
  rw [smul_smul] at w
  exact (opt (t*i) (k t u z)).not_gt w

lemma optimal_zero {p a b c : Space} {i j k : ℝ} (e : p = i • a + j • b + k • c)
    (h : prod3 p (i • a) ≤ 0) (g : prod3 p (j • b) ≤ 0) (l : prod3 p (k • c) ≤ 0) :
    p = 0 := by
  apply sqd_zero
  have d : sqd p = prod3 p (i • a) + prod3 p (j • b) + prod3 p (k • c) := by
    rw [e]; simp [sqd,prod3];ring
  linarith

end
end HexMesh.Cone.Trilinear

