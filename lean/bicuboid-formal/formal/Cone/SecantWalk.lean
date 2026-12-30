import Cone.TwoOrders
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {f : Walls} {v : Corner → Space} {s : ℝ}

def chord (v : Corner → Space) (x u w z : ℝ) :=
  triple (blend w (fun e => blend z (dx v e)))
         (blend x (fun b => blend z (dy v b)))
         (blend x (fun d => blend u (dz v d)))

lemma chord_eq (x u w z : ℝ) :
    chord v x u w z = pair x (fun b d => pair z (fun c g =>
      lin u (fun a => lin w (fun e => edges v b d a e c g)))) := by
  unfold chord
  simp_rw [middle,right,left,inter z x,inter w z,inter u z]
  rfl

lemma through_lin (x : ℝ) (k : Axis) (f : Bool → Bool → Bool → ℝ) :
    pick k (fun a b => lin x (f a b)) = lin x (fun i => pick k (fun a b => f a b i)) := by
  fin_cases k <;> simp [pick,lin]
  ring

lemma chord_pos (a : Supports f v) (hs : ∀ p, 0 < s * jac f p)
    {x u w z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : 0 < s * turn v u w 1 1) : 0 < s * chord v x u w z := by
  rw [chord_eq]
  apply pair_pos hx
  intro i
  rw [through_pair]
  apply pair_pos hz
  intro k
  simp_rw [through_lin]
  exact good_order a hs hu hw h i k

lemma independent {a b c : Space} {x y z : ℝ} (h : triple a b c ≠ 0)
    (e : x • a + y • b + z • c = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have dx : x * triple a b c = triple (x • a + y • b + z • c) b c := by simp [triple];ring
  have dy : y * triple a b c = triple a (x • a + y • b + z • c) c := by simp [triple];ring
  have dz : z * triple a b c = triple a b (x • a + y • b + z • c) := by simp [triple];ring
  rw [e] at dx dy dz
  have m : triple (0:Space) b c = 0 := by simp [triple]
  have n : triple a (0:Space) c = 0 := by simp [triple]
  have l : triple a b (0:Space) = 0 := by simp [triple]
  exact ⟨(mul_eq_zero.mp (dx.trans m)).resolve_right h,
    (mul_eq_zero.mp (dy.trans n)).resolve_right h,(mul_eq_zero.mp (dz.trans l)).resolve_right h⟩

lemma walk {x u z X w Z : ℝ} (h : chord v x u w Z ≠ 0)
    (e : point v x u z = point v X w Z) : x = X ∧ u = w ∧ z = Z := by
  have i : (x-X) • blend w (fun t => blend Z (dx v t)) +
      (u-w) • blend x (fun t => blend Z (dy v t)) +
      (z-Z) • blend x (fun t => blend u (dz v t)) = 0 := by
    rw [← xstep v X w Z,← ystep v x w Z,← zstep v x u Z]
    rw [add_sub_cancel,add_sub_cancel,add_sub_cancel]
    rw [e]
    abel
  obtain ⟨m,n,l⟩ := independent h i
  exact ⟨sub_eq_zero.mp m,sub_eq_zero.mp n,sub_eq_zero.mp l⟩

def Univalent (v : Corner → Space) : Prop :=
  ∀ ⦃x u z X w Z : ℝ⦄, x ∈ Set.Icc (0:ℝ) 1 → u ∈ Set.Icc (0:ℝ) 1 →
    z ∈ Set.Icc (0:ℝ) 1 → X ∈ Set.Icc (0:ℝ) 1 → w ∈ Set.Icc (0:ℝ) 1 →
    Z ∈ Set.Icc (0:ℝ) 1 → point v x u z = point v X w Z → x = X ∧ u = w ∧ z = Z

/-- The Q1 element map is globally injective, including the boundary. -/
theorem univalent (a : Frame f v) : Univalent v := by
  intro x u z X w Z hx hu hz hX hw hZ e
  obtain ⟨r,hs⟩ := a.det
  rcases pair_turn a.walls hs hu hw 1 1 with m|m
  · exact walk (right_ne_zero_of_mul (chord_pos a.walls hs hx hu hw hZ m).ne') e
  obtain ⟨i,j,k⟩ := walk (right_ne_zero_of_mul (chord_pos a.walls hs hX hw hu hz m).ne') e.symm
  exact ⟨i.symm,j.symm,k.symm⟩

end
end HexMesh.Cone.Trilinear

#print axioms HexMesh.Cone.Trilinear.univalent
