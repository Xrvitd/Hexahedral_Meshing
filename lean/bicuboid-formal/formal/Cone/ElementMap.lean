import Cone.CubeMiddle

/-! Coordinate differences of the Q1 interpolant are exactly affine,
including finite increments through a boundary point. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def point (v : Corner → Space) (x y z : ℝ) :=
  blend x (fun a => blend y (fun b => blend z (fun c => v (a,b,c))))

variable (v : Corner → Space) (x y z : ℝ)
lemma xstep (u : ℝ) :
    point v (x+u) y z - point v x y z = u • blend y (fun a => blend z (dx v a)) := by
  funext i
  simp only [point,dx,blend,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma ystep (u : ℝ) :
    point v x (y+u) z - point v x y z = u • blend x (fun b => blend z (dy v b)) := by
  funext i
  simp only [point,dy,blend,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zstep (u : ℝ) :
    point v x y (z+u) - point v x y z = u • blend x (fun d => blend y (dz v d)) := by
  funext i
  simp only [point,dz,blend,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma difference (u w t : ℝ) :
    triple (point v (x+u) y z - point v x y z)
           (point v x (y+w) z - point v x y z)
           (point v x y (z+t) - point v x y z) = (u*w*t)*jacobian v x y z := by
  rw [xstep,ystep,zstep]
  simp only [jacobian,triple,Pi.smul_apply,smul_eq_mul]
  ring

/-- One orientation for the entire closed reference cell. -/
def RegularQ1 (w : Corner → Space) : Prop :=
  ∃ r : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    ∀ z ∈ Set.Icc (0:ℝ) 1, 0 < r * jacobian w x y z

lemma nonzero (h : RegularQ1 v) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    jacobian v x y z ≠ 0 := by
  obtain ⟨r,hr⟩ := h
  exact right_ne_zero_of_mul (hr x hx y hy z hz).ne'

end
end HexMesh.Cone.Trilinear

#print axioms HexMesh.Cone.Trilinear.difference

