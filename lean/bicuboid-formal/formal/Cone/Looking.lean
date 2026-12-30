import Cone.Focused
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2400000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}

def mirror (p : Positions) : Positions := ![p 1,p 0,p 3,p 2,p 5,p 4,p 7,p 6,p 9,p 8,p 11,p 10]
lemma Picture.mirror_eq (h : Picture p o Ω) :
    Picture (mirror p) o Ω ∧ outside (mirror p) o = outside p o := by
  let f : Face → Face := ![0,1,2,4,3,9,6,7,8,5]
  refine Picture.move (j:=f) (neg_ne_zero.mpr (h.good.2.1 0)) ?_ ?_ ?_
  · intro i; fin_cases i
    · exact h.points 1
    · exact h.points 0
    · exact h.points 3
    · exact h.points 2
    · exact h.points 5
    · exact h.points 4
    · exact h.points 7
    · exact h.points 6
    · exact h.points 9
    · exact h.points 8
    · exact h.points 11
    · exact h.points 10
  · intro x; rw [ring_sum,ring_sum]
    change (x 0 + x 1) + (x 2 + x 4) + (x 3 + x 9) + (x 6 + x 7) + (x 8 + x 5) = _
    ring
  intro i; fin_cases i
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 0).rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 1).rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 2).rot.rot.rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 4).rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 3).rot.rot.rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 9).rot
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 6).rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 7).rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 8).rot.rot.rot.flip
  · simpa only [winding,one_mul,neg_mul,_root_.neg_neg] using (h.tile 5).rot.rot.rot

def Roof.mirror (f : Roof) : Roof :=
  ⟨f.B,f.A,f.D,f.C,f.Y,f.X,f.W,f.Z,
    f.b,f.a,f.d,f.c,f.k,f.hb,f.ha,f.hd,f.hc,f.ib,f.ia,f.id',f.ic,
    f.top.symm,f.xy.symm,f.wx.symm,f.zw.symm,f.yz.symm,
    by rw [swap₂]; exact neg_ne_zero.mpr f.turn_nz⟩

def Heading.mirror (h : Heading p o Ω) : Heading (Collar.mirror p) o Ω := by
  have x := h.lvl
  have y : h.l h.f.Y = 1 := by
    have t := congrArg h.l h.f.xy
    simp only [map_sub,map_smul,x.a0,x.b0,smul_zero,x.x1,zero_sub,neg_inj] at t
    exact t.symm
  have c : h.l h.f.C = 0 := by
    have t := congrArg h.l h.f.top
    simpa only [map_add,x.a0,x.b0,x.d0,zero_add] using t
  have g := h.matchP
  exact ⟨h.frame.mirror_eq.1,h.f.mirror,h.sign,h.l,⟨x.b0,x.a0,c,y⟩,h.pos,
    ⟨g.b',g.a',g.d',g.c',g.y',g.x',g.w',g.z'⟩⟩
end
end HexMesh.Cone.Collar

