import Cone.Halves

/-! Linear transport around an arbitrary cubical layer.
It uses just the ten registered cells, with no formula for their construction. -/
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 1250000

def Link (u v x y : H) (s t : ℝ) : Prop :=
  ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ s • x - t • y = i • u - j • v

variable {a b c d e f g h u v x y o : H} {s t r w : ℝ}

lemma Link.flip (l : Link u v x y s t) : Link v u y x t s := by
  obtain ⟨i,j,hi,hj,q⟩ := l
  exact ⟨j,i,hj,hi,by rw [←neg_sub, q,neg_sub]⟩

lemma Link.value (l : Link u v x y s t) (m : FormH) (hu : m u = 0) (hv : m v = 0) :
    s * m x = t * m y := by
  obtain ⟨i,j,_,_,eq⟩ := l
  have z := congrArg m eq
  simp only [map_sub,map_smul,smul_eq_mul,hu,hv,mul_zero,sub_zero] at z
  exact sub_eq_zero.mp z

lemma Diag.extend_link (q : Diag u v y x) (hs : 0 < s) :
    ∃ t, 0 < t ∧ Link u v x y s t := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,eq⟩ := q
  have z := congrArg (fun b : H => (s/l) • b) (sub_eq_sub_iff_add_eq_add.mpr
    (show i • u + k • y = j • v + l • x from eq))
  refine ⟨s/l*k,by positivity,s/l*i,s/l*j,by positivity,by positivity,?_⟩
  simp only [smul_sub,smul_smul,div_mul_cancel₀ _ hl.ne'] at z
  rw [sub_eq_sub_iff_add_eq_add] at z ⊢;rw [add_comm];exact z.symm

lemma Diag.close_link (q : Diag u v y x) (hs : 0 < s)
    (m : FormH) (hu : m u = 0) (hv : m v = 0) (ny : m y ≠ 0)
    (eq : s * m x = t * m y) : Link u v x y s t := by
  obtain ⟨k,_,z⟩ := q.extend_link hs
  rwa [←mul_right_cancel₀ ny ((z.value m hu hv).symm.trans eq)]

lemma Rise.off (p : Rise a b c d e f g h o) (nz : sgn (vol a b d o) ≠ 0) :
    plane a b d e ≠ 0 := by
  intro m
  apply nz
  rw [←p.depth,show vol a b d e = 0 from m,sgn_zero]

lemma Rise.loop (p : Rise a b c d e f g h o) (nz : sgn (vol a b d o) ≠ 0)
    (ab : Link a b e f s t) (bc : Link b c f g t r)
    (cd : Link c d g h r w) (hw : 0 < w) : Link d a h e w s := by
  let m := plane a b d
  have z : m c = 0 := p.low.flat
  exact p.da.close_link hw m (p₃ _ _ _) (p₁ _ _ _) (p.off nz)
    ((cd.value m z (p₃ _ _ _)).symm.trans (((ab.value m (p₁ _ _ _) (p₂ _ _ _)).trans
      (bc.value m (p₂ _ _ _) z)).symm))

lemma Rise.around (p : Rise a b c d e f g h o) (nz : sgn (vol a b d o) ≠ 0) :
    ∃ s t r w : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧ 0 < w ∧
    Link a b e f s t ∧ Link b c f g t r ∧ Link c d g h r w ∧ Link d a h e w s := by
  obtain ⟨t,ht,ab⟩ := p.ab.extend_link zero_lt_one
  obtain ⟨r,hr,bc⟩ := p.bc.extend_link ht
  obtain ⟨w,hw,cd⟩ := p.cd.extend_link hr
  exact ⟨1,t,r,w,zero_lt_one,ht,hr,hw,ab,bc,cd,p.loop nz ab bc cd hw⟩

end
end HexMesh.Cone.Collar
