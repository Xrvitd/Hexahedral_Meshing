import Cone.Shadow

namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 1600000
variable {a b c d e f g h u v x y o : Space} {L : H}

lemma no_three (q : D a b c d) (nz : J a b d o ≠ 0) {r s t : ℝ}
    (eq : s • hom c = r • hom b + t • hom d) : r = 0 := by
  have w := congrArg (plane (hom c) (hom d) (hom o)) eq
  simp only [map_add,map_smul,p₁,p₂,smul_eq_mul,mul_zero,add_zero] at w
  refine (mul_eq_zero.mp w.symm).resolve_right ?_
  change vol (hom c) (hom d) (hom o) (hom b) ≠ 0
  have m : sgn (vol (hom b) (hom c) (hom d) (hom o)) ≠ 0 := by rw [q.rot.third,q.next]; exact nz
  intro eq'
  apply m
  rw [swap₁,swap₂ (hom c) (hom b),swap₃ (hom c) (hom d) (hom b),eq']
  simp

lemma Shadow.reflect (ab : Shadow (hom a) (hom b) (hom e) (hom f) L)
    (dc : Shadow (hom d) (hom c) (hom h) (hom g) L)
    (xy : Shadow (hom x) (hom y) (hom u) (hom v) L)
    (q : D a b c d) (q' : D a b y x) (nz : J a b d o ≠ 0)
    (p : plane (hom a) (hom b) (hom d) L ≠ 0)
    (s : plane (hom a) (hom b) (hom x) L ≠ 0)
    (same : Alike e f g h v u) : Alike a b c d y x := by
  obtain ⟨r,i,j,k,l,eq,eq'⟩ := same
  have t := ab.pull dc q p eq
  have w := ab.pull xy q' s eq'
  have z : ab.x - r*ab.z ≠ 0 := by
    intro hz
    rw [hz,zero_smul,zero_add] at t
    have m := (mul_eq_zero.mp (no_three q nz t)).resolve_right ab.py.ne'
    rw [m,zero_mul,sub_zero] at hz
    exact ab.px.ne' hz
  apply_fun (fun v : H => (ab.x-r*ab.z)⁻¹ • v) at t w
  simp only [smul_add,smul_smul,inv_mul_cancel₀ z,one_smul] at t w
  exact ⟨_,_,_,_,_,t,w⟩

lemma Alike.rev (q : D a b c d) (nz : J a b d o ≠ 0)
    (h : Alike a b c d y x) : Alike b a d c x y := by
  obtain ⟨r,i,j,k,l,eq,eq'⟩ := h
  have n : r ≠ 0 := by
    intro z
    rw [z,zero_smul,zero_add] at eq
    have w : J b a c o ≠ 0 := by
      unfold J orient
      rw [swap₂,sgn_minus,q.next];exact neg_ne_zero.mpr nz
    have m := no_three q.rot.flip w (r:=1) (s:=j) (t:=i) (by rw [one_smul];exact eq.symm)
    exact one_ne_zero m
  apply_fun (fun v : H => r⁻¹ • v) at eq eq'
  simp only [smul_add,smul_smul,inv_mul_cancel₀ n,one_smul] at eq eq'
  exact ⟨_,_,_,_,_,eq.symm,eq'.symm⟩
end
end HexMesh.Cone.Collar
