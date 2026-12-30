import Cone.CubeMinors
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {f : Walls} {v : Corner → Space} {s : ℝ}

lemma part000 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 0 0 := by
  have h : coefficient (edges v) 0 0 0 =
      sideTerm v (false,false,false) 0 (true,false,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,false,false) 0 (true,false,false) (by decide))

lemma part001 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 0 1 := by
  have h : coefficient (edges v) 0 0 1 =
      sideTerm v (false,false,false) 0 (true,false,true) +
      sideTerm v (false,false,false) 1 (false,true,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,false,false) 0 (true,false,true) (by decide))
    (side_pos a hs (false,false,false) 1 (false,true,true) (by decide)))

lemma part002 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 0 2 := by
  have h : coefficient (edges v) 0 0 2 =
      sideTerm v (false,false,true) 0 (true,false,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,false,true) 0 (true,false,true) (by decide))

lemma part010 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 1 0 := by
  have h : coefficient (edges v) 0 1 0 =
      sideTerm v (false,false,false) 0 (true,true,false) +
      sideTerm v (false,false,false) 2 (false,true,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,false,false) 0 (true,true,false) (by decide))
    (side_pos a hs (false,false,false) 2 (false,true,true) (by decide)))

lemma part011 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 1 1 := by
  have h : coefficient (edges v) 0 1 1 =
      sideTerm v (false,false,false) 0 (true,true,true) +
      sideTerm v (false,true,false) 0 (true,false,true) +
      sideTerm v (false,false,true) 0 (true,true,false) +
      sideTerm v (false,true,true) 0 (true,false,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (add_pos (add_pos (side_pos a hs (false,false,false) 0 (true,true,true) (by decide))
    (side_pos a hs (false,true,false) 0 (true,false,true) (by decide)))
    (side_pos a hs (false,false,true) 0 (true,true,false) (by decide)))
    (side_pos a hs (false,true,true) 0 (true,false,false) (by decide)))

lemma part012 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 1 2 := by
  have h : coefficient (edges v) 0 1 2 =
      sideTerm v (false,false,true) 0 (true,true,true) +
      sideTerm v (false,false,true) 2 (false,true,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,false,true) 0 (true,true,true) (by decide))
    (side_pos a hs (false,false,true) 2 (false,true,false) (by decide)))

lemma part020 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 2 0 := by
  have h : coefficient (edges v) 0 2 0 =
      sideTerm v (false,true,false) 0 (true,true,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,true,false) 0 (true,true,false) (by decide))

lemma part021 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 2 1 := by
  have h : coefficient (edges v) 0 2 1 =
      sideTerm v (false,true,false) 0 (true,true,true) +
      sideTerm v (false,true,false) 1 (false,false,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,true,false) 0 (true,true,true) (by decide))
    (side_pos a hs (false,true,false) 1 (false,false,true) (by decide)))

lemma part022 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 0 2 2 := by
  have h : coefficient (edges v) 0 2 2 =
      sideTerm v (false,true,true) 0 (true,true,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,true,true) 0 (true,true,true) (by decide))

lemma part100 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 0 0 := by
  have h : coefficient (edges v) 1 0 0 =
      sideTerm v (false,false,false) 1 (true,true,false) +
      sideTerm v (false,false,false) 2 (true,false,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,false,false) 1 (true,true,false) (by decide))
    (side_pos a hs (false,false,false) 2 (true,false,true) (by decide)))

lemma part101 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 0 1 := by
  have h : coefficient (edges v) 1 0 1 =
      sideTerm v (false,false,false) 1 (true,true,true) +
      sideTerm v (true,false,false) 1 (false,true,true) +
      sideTerm v (false,false,true) 1 (true,true,false) +
      sideTerm v (true,false,true) 1 (false,true,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (add_pos (add_pos (side_pos a hs (false,false,false) 1 (true,true,true) (by decide))
    (side_pos a hs (true,false,false) 1 (false,true,true) (by decide)))
    (side_pos a hs (false,false,true) 1 (true,true,false) (by decide)))
    (side_pos a hs (true,false,true) 1 (false,true,false) (by decide)))

lemma part102 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 0 2 := by
  have h : coefficient (edges v) 1 0 2 =
      sideTerm v (false,false,true) 1 (true,true,true) +
      sideTerm v (false,false,true) 2 (true,false,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,false,true) 1 (true,true,true) (by decide))
    (side_pos a hs (false,false,true) 2 (true,false,false) (by decide)))

lemma part110 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 1 0 := by
  have h : coefficient (edges v) 1 1 0 =
      sideTerm v (false,false,false) 2 (true,true,true) +
      sideTerm v (true,false,false) 2 (false,true,true) +
      sideTerm v (false,true,false) 2 (true,false,true) +
      sideTerm v (true,true,false) 2 (false,false,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (add_pos (add_pos (side_pos a hs (false,false,false) 2 (true,true,true) (by decide))
    (side_pos a hs (true,false,false) 2 (false,true,true) (by decide)))
    (side_pos a hs (false,true,false) 2 (true,false,true) (by decide)))
    (side_pos a hs (true,true,false) 2 (false,false,true) (by decide)))

lemma part111 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 1 1 := by
  have h : coefficient (edges v) 1 1 1 =
      insideTerm v (false,false,false) * 2 +
      insideTerm v (true,true,true) * 2 := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,insideTerm,tetra,sign,twin,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add,←mul_assoc]
  exact (add_pos (mul_pos (inside_pos a hs (false,false,false)) (by norm_num)) (mul_pos (inside_pos a hs (true,true,true)) (by norm_num)))

lemma part112 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 1 2 := by
  have h : coefficient (edges v) 1 1 2 =
      sideTerm v (false,false,true) 2 (true,true,false) +
      sideTerm v (true,false,true) 2 (false,true,false) +
      sideTerm v (false,true,true) 2 (true,false,false) +
      sideTerm v (true,true,true) 2 (false,false,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (add_pos (add_pos (side_pos a hs (false,false,true) 2 (true,true,false) (by decide))
    (side_pos a hs (true,false,true) 2 (false,true,false) (by decide)))
    (side_pos a hs (false,true,true) 2 (true,false,false) (by decide)))
    (side_pos a hs (true,true,true) 2 (false,false,false) (by decide)))

lemma part120 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 2 0 := by
  have h : coefficient (edges v) 1 2 0 =
      sideTerm v (false,true,false) 1 (true,false,false) +
      sideTerm v (false,true,false) 2 (true,true,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,true,false) 1 (true,false,false) (by decide))
    (side_pos a hs (false,true,false) 2 (true,true,true) (by decide)))

lemma part121 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 2 1 := by
  have h : coefficient (edges v) 1 2 1 =
      sideTerm v (false,true,false) 1 (true,false,true) +
      sideTerm v (true,true,false) 1 (false,false,true) +
      sideTerm v (false,true,true) 1 (true,false,false) +
      sideTerm v (true,true,true) 1 (false,false,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (add_pos (add_pos (side_pos a hs (false,true,false) 1 (true,false,true) (by decide))
    (side_pos a hs (true,true,false) 1 (false,false,true) (by decide)))
    (side_pos a hs (false,true,true) 1 (true,false,false) (by decide)))
    (side_pos a hs (true,true,true) 1 (false,false,false) (by decide)))

lemma part122 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 1 2 2 := by
  have h : coefficient (edges v) 1 2 2 =
      sideTerm v (false,true,true) 1 (true,false,true) +
      sideTerm v (false,true,true) 2 (true,true,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,true,true) 1 (true,false,true) (by decide))
    (side_pos a hs (false,true,true) 2 (true,true,false) (by decide)))

lemma part200 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 0 0 := by
  have h : coefficient (edges v) 2 0 0 =
      sideTerm v (true,false,false) 0 (false,false,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,false,false) 0 (false,false,false) (by decide))

lemma part201 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 0 1 := by
  have h : coefficient (edges v) 2 0 1 =
      sideTerm v (true,false,false) 0 (false,false,true) +
      sideTerm v (true,false,false) 1 (true,true,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,false,false) 0 (false,false,true) (by decide))
    (side_pos a hs (true,false,false) 1 (true,true,true) (by decide)))

lemma part202 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 0 2 := by
  have h : coefficient (edges v) 2 0 2 =
      sideTerm v (true,false,true) 0 (false,false,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,false,true) 0 (false,false,true) (by decide))

lemma part210 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 1 0 := by
  have h : coefficient (edges v) 2 1 0 =
      sideTerm v (true,false,false) 0 (false,true,false) +
      sideTerm v (true,false,false) 2 (true,true,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,false,false) 0 (false,true,false) (by decide))
    (side_pos a hs (true,false,false) 2 (true,true,true) (by decide)))

lemma part211 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 1 1 := by
  have h : coefficient (edges v) 2 1 1 =
      sideTerm v (true,false,false) 0 (false,true,true) +
      sideTerm v (true,true,false) 0 (false,false,true) +
      sideTerm v (true,false,true) 0 (false,true,false) +
      sideTerm v (true,true,true) 0 (false,false,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (add_pos (add_pos (side_pos a hs (true,false,false) 0 (false,true,true) (by decide))
    (side_pos a hs (true,true,false) 0 (false,false,true) (by decide)))
    (side_pos a hs (true,false,true) 0 (false,true,false) (by decide)))
    (side_pos a hs (true,true,true) 0 (false,false,false) (by decide)))

lemma part212 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 1 2 := by
  have h : coefficient (edges v) 2 1 2 =
      sideTerm v (true,false,true) 0 (false,true,true) +
      sideTerm v (true,false,true) 2 (true,true,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,false,true) 0 (false,true,true) (by decide))
    (side_pos a hs (true,false,true) 2 (true,true,false) (by decide)))

lemma part220 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 2 0 := by
  have h : coefficient (edges v) 2 2 0 =
      sideTerm v (true,true,false) 0 (false,true,false) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,true,false) 0 (false,true,false) (by decide))

lemma part221 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 2 1 := by
  have h : coefficient (edges v) 2 2 1 =
      sideTerm v (true,true,false) 0 (false,true,true) +
      sideTerm v (true,true,false) 1 (true,false,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,true,false) 0 (false,true,true) (by decide))
    (side_pos a hs (true,true,false) 1 (true,false,true) (by decide)))

lemma part222 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * coefficient (edges v) 2 2 2 := by
  have h : coefficient (edges v) 2 2 2 =
      sideTerm v (true,true,true) 0 (false,true,true) := by
    simp [coefficient,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,true,true) 0 (false,true,true) (by decide))

theorem signs (a : Supports f v) (hs : ∀ p, 0 < s * jac f p)
    (i j k : Axis) : 0 < s * coefficient (edges v) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact part000 a hs
  · exact part001 a hs
  · exact part002 a hs
  · exact part010 a hs
  · exact part011 a hs
  · exact part012 a hs
  · exact part020 a hs
  · exact part021 a hs
  · exact part022 a hs
  · exact part100 a hs
  · exact part101 a hs
  · exact part102 a hs
  · exact part110 a hs
  · exact part111 a hs
  · exact part112 a hs
  · exact part120 a hs
  · exact part121 a hs
  · exact part122 a hs
  · exact part200 a hs
  · exact part201 a hs
  · exact part202 a hs
  · exact part210 a hs
  · exact part211 a hs
  · exact part212 a hs
  · exact part220 a hs
  · exact part221 a hs
  · exact part222 a hs

theorem signed (a : Frame f v) : ∃ r : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1, 0 < r * jacobian v x y z := by
  obtain ⟨r,h⟩ := a.det
  refine ⟨r,fun x hx y hy z hz => ?_⟩
  rw [expansion]
  exact all_pos hx hy hz (signs a.walls h)

end
end HexMesh.Cone.Trilinear

#print axioms HexMesh.Cone.Trilinear.signed

