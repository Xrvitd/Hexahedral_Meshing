import Cone.Closest

/-! At a closest point on a boundary face the coefficient of the
corresponding column must point into the reference cube. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open Set

def level (a : Bool) : ℝ := if a then 1 else 0

def FaceLaw (g : Form) (a : Bool) (F : ℝ → ℝ → ℝ → Space) : Prop :=
  (∀ y z, val g (F (level a) y z) = 0) ∧
    ∀ y ∈ unitBox, ∀ z ∈ unitBox, 0 < val g (F (1-level a) y z)

lemma values (g : Form) (v : Corner → Space) (x y z : ℝ) :
    val g (point v x y z) =
      lin x (fun i => lin y (fun j => lin z (fun k => val g (v (i,j,k))))) := by
  have t (r : ℝ) (l : Bool → Space) : val g (blend r l) = lin r (fun a => val g (l a)) :=
    val_blend g _ _ _ _ (by ring)
  unfold point
  simp_rw [t]

lemma face_law {g : Form} {v : Corner → Space} {a : Bool} {F : ℝ → ℝ → ℝ → Space}
    (ev : ∀ x y z, val g (F x y z) =
      lin x (fun i => lin y (fun j => lin z (fun k => val g (v (i,j,k))))))
    (l : ∀ i j k, if i = a then val g (v (i,j,k)) = 0 else 0 < val g (v (i,j,k))) :
    FaceLaw g a F := by
  constructor
  · intro y z
    have t (j k : Bool) : val g (v (a,j,k)) = 0 := by simpa using l a j k
    rw [ev]
    cases a <;> simp [lin,level,t]
  intro y hy z hz
  have d : 0 < (1:ℝ) * lin y (fun j => lin z (fun k => val g (v (!a,j,k)))) := by
    apply lin_pos hy
    intro j
    apply lin_pos hz
    intro k
    cases a
    · simpa using l true j k
    simpa using l false j k
  rw [ev]
  cases a <;> simpa [lin,level] using d

variable {f : Walls} {v : Corner → Space}
lemma face₀ (h : Frame f v) (a : Bool) :
    FaceLaw (inward f (0,a)) a (point v) := by
  apply face_law (values _ v)
  exact fun i j k => h.walls (i,j,k) (0,a)
lemma face₁ (h : Frame f v) (a : Bool) :
    FaceLaw (inward f (1,a)) a (fun x y z => point v z x y) := by
  apply face_law (v := fun c => v (c.2.2,c.1,c.2.1))
  · intro x y z
    simp_rw [values,inter z x,inter z y]
  exact fun i j k => h.walls (k,i,j) (1,a)
lemma face₂ (h : Frame f v) (a : Bool) :
    FaceLaw (inward f (2,a)) a (fun x y z => point v y z x) := by
  apply face_law (v := fun c => v (c.2.1,c.2.2,c.1))
  · intro x y z
    simp_rw [values,inter z x,inter y x]
  exact fun i j k => h.walls (j,k,i) (2,a)

lemma motion {F : ℝ → ℝ → ℝ → Space} {P a b c : Space} {x y z i j k : ℝ}
    (hy : y ∈ unitBox) (hz : z ∈ unitBox)
    (e : P - F x y z = i • a + j • b + k • c)
    (ea : ∀ t, F (x+t) y z - F x y z = t • a)
    (eb : ∀ t, F x (y+t) z - F x y z = t • b)
    (ec : ∀ t, F x y (z+t) - F x y z = t • c)
    (law : ∀ d, ∃ g, 0 ≤ val g P ∧ FaceLaw g d F) :
    feasible x i := by
  have move (d : Bool) (h : x = level d) : 0 ≤ i * (1-2*x) := by
    obtain ⟨g,p,on,op⟩ := law d
    have u : val g (F x y z) = 0 := h.symm ▸ on y z
    have vb : val g (b + F x y z) = 0 := by
      have t := sub_eq_iff_eq_add.mp (eb 1)
      rw [one_smul] at t
      rw [←t,h];exact on _ _
    have vc : val g (c + F x y z) = 0 := by
      have t := sub_eq_iff_eq_add.mp (ec 1)
      rw [one_smul] at t
      rw [←t,h];exact on _ _
    have va : 0 < val g ((1-2*x) • a + F x y z) := by
      rw [← sub_eq_iff_eq_add.mp (ea (1-2*x)),show x+(1-2*x) = 1-level d by linarith]
      exact op _ hy _ hz
    have eq : i*(1-2*x) * val g ((1-2*x) • a + F x y z) = val g P := by
      rw [sub_eq_iff_eq_add.mp e]
      have sign : (1-2*x)^2 = 1 := by rw [h];cases d <;> norm_num [level]
      have iden : val g (i • a + j • b + k • c + F x y z) =
          i*(1-2*x) * val g ((1-2*x) • a + F x y z) +
          j*val g (b + F x y z) + k*val g (c + F x y z) +
          (1-i*(1-2*x)-j-k)*val g (F x y z) +
          i*(1-(1-2*x)^2)*(val g a - g.w) := by
        simp only [val,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [iden,vb,vc,u,sign];ring
    exact nonneg_of_mul_nonneg_left (eq.symm ▸ p) va
  constructor
  · intro h
    simpa [h] using move false h
  intro h
  have n := move true h
  rw [h] at n
  linarith

end
end HexMesh.Cone.Trilinear

