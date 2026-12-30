import Cone.HingeMark
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma flat_ray (a : Vista p o Ω) (flat : Flat p 1) : OpenRay p o := by
  have e : J (p 6) (p 5) (p 2) o = sense p o 0 := upper_turn a.pic 1
  have v : J (p 6) (p 5) (p 10) o = -sense p o 0 := (lower_wall a.pic 1).2
  have vol0 : orient (p 6) (p 5) (p 2) o ≠ 0 := nzJ (by rw [e];exact a.pic.good.2.1 0)
  obtain ⟨i,j,k,r,g⟩ := expand4 vol0 (hom (p 10))
  have neg : k < 0 := by
    refine coef_neg (show J (p 6) (p 5) (p 2) o ≠ 0 by rw [e];exact a.pic.good.2.1 0)
      (v.trans (congrArg Neg.neg e.symm)) ?_
    unfold orient
    rw [g]
    exact Axes.vol_expand (p:=⟨hom (p 6),hom (p 5),hom (p 2),hom o⟩) _ _ _ _
  have r0 : r = 0 := by
    change vol (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10)) = 0 at flat
    rw [g,vadd,vadd,vadd,vmul,vmul,vmul,vmul,on₁,on₂,on₃,mul_zero,mul_zero,mul_zero,
      zero_add,zero_add,zero_add] at flat
    exact (mul_eq_zero.mp flat).resolve_right vol0
  rw [r0,zero_smul,add_zero] at g
  have pi : 0 < i := by
    obtain ⟨m,s⟩ := (upper_wall a.pic 2).2
    have h : 0 < m (hom (p 2)) := bright_wall a.pic a.up 2 s 1 (by decide) (by decide)
    have y : 0 < m (hom (p 6)) := (upper_lamp a.pic a.up 2 s).2.1
    have z : m (hom (p 5)) = 0 := s.d0
    have t := s.nonneg _ (a.pic.points 10)
    rw [g,map_add,map_add,map_smul,map_smul,map_smul,z,smul_zero,add_zero,
      smul_eq_mul,smul_eq_mul] at t
    exact pos_of_mul_pos_left (by linarith only [t,mul_neg_of_neg_of_pos neg h]) y.le
  have pj : 0 ≤ j := by
    obtain ⟨m,s⟩ := (upper_wall a.pic 0).2
    have h : m (hom (p 2)) = 0 := s.b0
    have y : m (hom (p 6)) = 0 := s.c0
    have z : 0 < m (hom (p 5)) := (upper_lamp a.pic a.up 0 s).1
    have t := s.nonneg _ (a.pic.points 10)
    rw [g,map_add,map_add,map_smul,map_smul,map_smul,y,h,smul_zero,smul_zero,zero_add,add_zero,
      smul_eq_mul] at t
    exact nonneg_of_mul_nonneg_left t z
  exact ⟨i,j,-k,0,pi,pj,neg_pos.mpr neg,le_rfl,by simpa using g⟩
end
end HexMesh.Cone.Collar.Window
