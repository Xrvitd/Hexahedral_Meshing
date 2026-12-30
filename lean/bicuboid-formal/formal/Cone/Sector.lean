import Cone.ElementMap
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {f : Walls} {v : Corner → Space} {s : ℝ}

/-- Split the repeated y coordinate into two independent arguments. -/
def sector (v : Corner → Space) (i k : Axis) (a e : Bool) :=
  pick k (fun c g => pick i (fun b d => edges v b d a e c g))

lemma way0001 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 0 0 false true := by
  have h : sector v 0 0 false true =
      sideTerm v (false,true,false) 2 (false,false,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,true,false) 2 (false,false,true) (by decide))

lemma way0010 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 0 0 true false := by
  have h : sector v 0 0 true false =
      sideTerm v (false,true,false) 0 (true,false,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,true,false) 0 (true,false,false) (by decide))

lemma way0101 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 0 1 false true := by
  have h : sector v 0 1 false true =
      sideTerm v (false,false,false) 0 (true,true,true) +
      sideTerm v (false,false,true) 0 (true,true,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,false,false) 0 (true,true,true) (by decide))
    (side_pos a hs (false,false,true) 0 (true,true,false) (by decide)))

lemma way0110 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 0 1 true false := by
  have h : sector v 0 1 true false =
      sideTerm v (false,true,false) 0 (true,false,true) +
      sideTerm v (false,true,true) 0 (true,false,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,true,false) 0 (true,false,true) (by decide))
    (side_pos a hs (false,true,true) 0 (true,false,false) (by decide)))

lemma way0201 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 0 2 false true := by
  have h : sector v 0 2 false true =
      sideTerm v (false,true,true) 2 (false,false,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,true,true) 2 (false,false,false) (by decide))

lemma way0210 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 0 2 true false := by
  have h : sector v 0 2 true false =
      sideTerm v (false,true,true) 0 (true,false,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (false,true,true) 0 (true,false,true) (by decide))

lemma way1001 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 1 0 false true := by
  have h : sector v 1 0 false true =
      sideTerm v (false,true,false) 2 (true,false,true) +
      sideTerm v (true,true,false) 2 (false,false,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,true,false) 2 (true,false,true) (by decide))
    (side_pos a hs (true,true,false) 2 (false,false,true) (by decide)))

lemma way1010 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 1 0 true false := by
  have h : sector v 1 0 true false =
      sideTerm v (false,false,false) 2 (true,true,true) +
      sideTerm v (true,false,false) 2 (false,true,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (false,false,false) 2 (true,true,true) (by decide))
    (side_pos a hs (true,false,false) 2 (false,true,true) (by decide)))

lemma way1201 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 1 2 false true := by
  have h : sector v 1 2 false true =
      sideTerm v (true,true,true) 2 (false,false,false) +
      sideTerm v (false,true,true) 2 (true,false,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,true,true) 2 (false,false,false) (by decide))
    (side_pos a hs (false,true,true) 2 (true,false,false) (by decide)))

lemma way1210 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 1 2 true false := by
  have h : sector v 1 2 true false =
      sideTerm v (true,false,true) 2 (false,true,false) +
      sideTerm v (false,false,true) 2 (true,true,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,false,true) 2 (false,true,false) (by decide))
    (side_pos a hs (false,false,true) 2 (true,true,false) (by decide)))

lemma way2001 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 2 0 false true := by
  have h : sector v 2 0 false true =
      sideTerm v (true,true,false) 2 (true,false,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,true,false) 2 (true,false,true) (by decide))

lemma way2010 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 2 0 true false := by
  have h : sector v 2 0 true false =
      sideTerm v (true,true,false) 0 (false,false,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,true,false) 0 (false,false,false) (by decide))

lemma way2101 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 2 1 false true := by
  have h : sector v 2 1 false true =
      sideTerm v (true,false,true) 0 (false,true,false) +
      sideTerm v (true,false,false) 0 (false,true,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,false,true) 0 (false,true,false) (by decide))
    (side_pos a hs (true,false,false) 0 (false,true,true) (by decide)))

lemma way2110 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 2 1 true false := by
  have h : sector v 2 1 true false =
      sideTerm v (true,true,true) 0 (false,false,false) +
      sideTerm v (true,true,false) 0 (false,false,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  simp only [mul_add]
  exact (add_pos (side_pos a hs (true,true,true) 0 (false,false,false) (by decide))
    (side_pos a hs (true,true,false) 0 (false,false,true) (by decide)))

lemma way2201 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 2 2 false true := by
  have h : sector v 2 2 false true =
      sideTerm v (true,true,true) 2 (true,false,false) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,true,true) 2 (true,false,false) (by decide))

lemma way2210 (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) :
    0 < s * sector v 2 2 true false := by
  have h : sector v 2 2 true false =
      sideTerm v (true,true,true) 0 (false,false,true) := by
    simp [sector,pick,edges,dx,dy,dz,triple,sideTerm,tetra,sign,after,before,changeBit,vol_hom,det3,diffPt]
    ring
  rw [h]
  exact (side_pos a hs (true,true,true) 0 (false,false,true) (by decide))

lemma cross_sector (a : Supports f v) (hs : ∀ p, 0 < s * jac f p)
    (i k : Axis) (h : ¬(i = 1 ∧ k = 1)) :
    0 < s * sector v i k false true ∧ 0 < s * sector v i k true false := by
  fin_cases i <;> fin_cases k
  · exact ⟨way0001 a hs,way0010 a hs⟩
  · exact ⟨way0101 a hs,way0110 a hs⟩
  · exact ⟨way0201 a hs,way0210 a hs⟩
  · exact ⟨way1001 a hs,way1010 a hs⟩
  · exact (h (by decide)).elim
  · exact ⟨way1201 a hs,way1210 a hs⟩
  · exact ⟨way2001 a hs,way2010 a hs⟩
  · exact ⟨way2101 a hs,way2110 a hs⟩
  · exact ⟨way2201 a hs,way2210 a hs⟩

end
end HexMesh.Cone.Trilinear

