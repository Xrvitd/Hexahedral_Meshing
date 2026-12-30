import Cone.Sector

/-! Two orders of the same three axis increments. The only mixed
coefficient that can have the wrong sign is the central one. Its
sum over the two orders has the correct sign. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {f : Walls} {v : Corner → Space} {s : ℝ}

lemma lin_pos {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {a : Bool → ℝ}
    (h : ∀ i, 0 < s * a i) : 0 < s * lin x a := by
  have e : s * lin x a = (1-x)*(s*a false) + x*(s*a true) := by
    unfold lin;ring
  rw [e]
  obtain r|r := hx.1.eq_or_lt
  · subst x;simpa using h false
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) (h _).le) (mul_pos r (h _))

def turn (v : Corner → Space) (u w : ℝ) (i k : Axis) :=
  lin u (fun a => lin w (sector v i k a))

lemma pair_turn (a : Supports f v) (hs : ∀ p, 0 < s * jac f p)
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) (i k : Axis) :
    0 < s * turn v u w i k ∨ 0 < s * turn v w u i k := by
  have hp : 0 < s * (turn v u w i k + turn v w u i k) := by
    have eq : turn v u w i k + turn v w u i k =
        lin u (fun b => lin w (fun d => sector v i k b d + sector v i k d b)) := by
      simp only [turn,lin];ring
    rw [eq]
    apply lin_pos hu
    intro b
    apply lin_pos hw
    intro d
    cases b <;> cases d
    · rw [mul_add]
      exact add_pos (signs a hs i 0 k) (signs a hs i 0 k)
    · have r : sector v i k false true + sector v i k true false =
          coefficient (edges v) i 1 k := by
        fin_cases k <;> simp [sector,coefficient,pick]
        ring
      rw [r]
      exact signs a hs i 1 k
    · have r : sector v i k true false + sector v i k false true =
          coefficient (edges v) i 1 k := by
        fin_cases k <;> simp [sector,coefficient,pick] <;> ring
      rw [r]
      exact signs a hs i 1 k
    · rw [mul_add]
      exact add_pos (signs a hs i 2 k) (signs a hs i 2 k)
  rw [mul_add] at hp
  exact lt_or_lt_of_add_lt_add (by simpa using hp :
    0+0 < s * turn v u w i k + s * turn v w u i k)

lemma good_order (a : Supports f v) (hs : ∀ p, 0 < s * jac f p)
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (h : 0 < s * turn v u w 1 1) (i k : Axis) : 0 < s * turn v u w i k := by
  by_cases t : i = 1 ∧ k = 1
  · simpa [t.1,t.2] using h
  obtain ⟨m,n⟩ := cross_sector a hs i k t
  apply lin_pos hu
  intro b
  apply lin_pos hw
  intro d
  cases b <;> cases d
  · exact signs a hs i 0 k
  · exact m
  · exact n
  · exact signs a hs i 2 k

end
end HexMesh.Cone.Trilinear

