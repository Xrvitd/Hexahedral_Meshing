import Cone.SkewBar
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma side_point {a b c d : Space} (w : orient a b c d ≠ 0) :
    ∃ n : FormH, 0 < n (hom a) ∧ n (hom b)=0 ∧ n (hom c)=0 ∧ n (hom d)=0 := by
  let u := plane (hom b) (hom c) (hom d)
  have e : u (hom a) ≠ 0 := by
    change vol (hom b) (hom c) (hom d) (hom a) ≠ 0
    rw [←cycle,swap₁,neg_ne_zero]
    exact w
  exact ⟨u (hom a) • u,by simpa using mul_self_pos.mpr e,by simp [u],by simp [u],by simp [u]⟩

lemma side_two (v : Vista p o Ω) :
    ∃ n : FormH, 0 < n (hom (p 10)) ∧ n (hom (p 9))=0 ∧ n (hom (p 11))=0 ∧ n (hom (p 4))=0 := by
  obtain ⟨l,s,y⟩ := v.down
  have j : J (p 10) (p 9) (p 11) o ≠ 0 :=
    (center_sign v.pic 1).symm ▸ neg_ne_zero.mpr (v.pic.good.2.1 0)
  have a : Support Ω o (p 10) (p 9) (p 8) (p 11) l :=
    ⟨s.pos,s.d0,s.a0,s.b0,s.c0,s.nonneg⟩
  apply side_point
  exact nzJ (by rw [nearer a j (show 0 < l (hom (p 4)) from far_positive v.pic s y 3)];exact j)

lemma ledge (v : Vista p o Ω) :
    ∃ n : FormH, n (hom (p 5))=0 ∧ n (hom (p 4))=0 ∧ n (hom (p 11))=0 ∧
      n (hom (p 9)) < 0 ∧ 0 < n (hom (p 1)) := by
  obtain ⟨f,s⟩ := (upper_wall v.pic 2).2
  obtain ⟨g,t⟩ := (upper_wall v.swap.pic 0).2
  have a : Support Ω o (p 5) (p 4) (p 0) (p 1) f :=
    ⟨s.pos,s.d0,s.c0,s.b0,s.a0,s.nonneg⟩
  have b : Support Ω o (p 5) (p 4) (p 8) (p 9) g :=
    ⟨t.pos,t.d0,t.c0,t.b0,t.a0,t.nonneg⟩
  have u : J (p 5) (p 4) (p 1) o = sense p o 0 := upper_turn v.pic 2
  have w : J (p 5) (p 4) (p 9) o = -sense p o 0 := (lower_wall v.pic 2).2
  have nz := v.pic.good.2.1 0
  have l : J (p 5) (p 4) (p 1) (p 11) = sense p o 0 :=
    (nearer a (u.symm ▸ nz) (upper_lamp v.pic v.up 2 s).2.2.1).trans u
  have r : J (p 5) (p 4) (p 9) (p 11) = -sense p o 0 :=
    (nearer b (w.symm ▸ neg_ne_zero.mpr nz) (bright_wall v.swap.pic v.down 0 t 2
      (by decide) (by decide))).trans w
  let k := plane (hom (p 5)) (hom (p 4)) (hom (p 11))
  have x : sgn (k (hom (p 9))) = sense p o 0 := by
    change sgn (vol _ _ _ _) = _
    rw [swap₃,sgn_minus,show sgn (vol _ _ _ _) = _ from r,_root_.neg_neg]
  have y : sgn (k (hom (p 1))) = -sense p o 0 := by
    change sgn (vol _ _ _ _) = _
    rw [swap₃,sgn_minus,show sgn (vol _ _ _ _) = _ from l]
  have j : k (hom (p 9)) ≠ 0 := by intro e;rw [e,sgn_zero] at x;exact nz x.symm
  have z : k (hom (p 9))*k (hom (p 1)) < 0 := by
    have q : sgn (k (hom (p 9))*k (hom (p 1))) = -1 := by
      rw [sgn_mul,y,←x,mul_neg,sgn_sq j]
    rcases lt_trichotomy 0 (k (hom (p 9))*k (hom (p 1))) with e|e|e
    · rw [sgn_pos e] at q;norm_num at q
    · rw [←e,sgn_zero] at q;norm_num at q
    exact e
  refine ⟨(-k (hom (p 9))) • k,by simp [k],by simp [k],by simp [k],?_,?_⟩
  · simp only [LinearMap.smul_apply,smul_eq_mul,neg_mul]
    exact neg_neg_of_pos (mul_self_pos.mpr j)
  · simpa only [LinearMap.smul_apply,smul_eq_mul,neg_mul] using neg_pos.mpr z
end
end HexMesh.Cone.Collar.Window
