import Cone.ShapePrism

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

namespace Prism
set_option maxHeartbeats 9600000
theorem ends {u : ℝ} (h : 0 ≤ u) (i j k : Bool) :
    (atCorner (cell (6+u)) i j k).condition < 2*(6+u) := by
  apply improves _ (by positivity) (not_flat h i j k)
  cases i <;> cases j <;> cases k <;>
    simp [Matrix.cons_val_two,diffTest,atCorner,Cols.pairing,dot,Cols.volume,triple,Cols.co,cross,
      dx,dy,dz,cell] <;> rw [← sub_pos] <;> ring_nf <;> positivity

theorem halfway {u : ℝ} (h : 0 ≤ u) :
    (6+u)^2 / 160 < kappa (cell (6+u)) 0 (1/2) 0 := by
  have nz : (gradient (cell (6+u)) 0 (1/2) 0).volume ≠ 0 :=
    nonzero _ _ _ _ (signed (frame h)) (by simp) (by norm_num) (by simp)
  apply exceeds _ nz
  simp [Matrix.cons_val_two,diffTest,gradient,blend,Cols.pairing,dot,Cols.volume,triple,Cols.co,cross,
    dx,dy,dz,cell]
  rw [← sub_pos]
  ring_nf
  positivity
end Prism

/-- No fixed factor times the largest of the eight corner condition
numbers gives an upper bound throughout a planar convex hexahedron. -/
theorem corner_gap {R : ℝ} (hr : 0 < R) :
    ∃ (v : Corner → Space) (f : Walls), Frame f v ∧ RegularQ1 v ∧ HomeomorphicQ1 v ∧
      ∀ i j k, R * kappa v (bit i) (bit j) (bit k) < kappa v 0 (1/2) 0 := by
  have h := show 0 ≤ 320*R by positivity
  have s := Prism.frame h
  refine ⟨_,_,s,signed s,physical s,?_⟩
  intro i j k
  rw [show kappa (Prism.cell (6+320*R)) (bit i) (bit j) (bit k) =
    (atCorner (Prism.cell (6+320*R)) i j k).condition by rw [kappa,at_bit]]
  apply (mul_lt_mul_of_pos_left (Prism.ends h i j k) hr).trans
  apply lt_trans _ (Prism.halfway h)
  linarith only [hr]

end
end HexMesh.Cone.Trilinear.Shape

