import Cone.Rotate
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive

lemma Roof.turn_nz (f : Roof) : vol f.B f.C f.A f.Y ≠ 0 := by
  have cy : f.C = f.B + f.D - f.A := eq_sub_of_add_eq (by rw [add_comm,f.top])
  have xy : vol f.A f.B f.D f.Y = vol f.A f.B f.D f.X := by
    have q := congrArg (plane f.A f.B f.D) f.xy
    simp only [map_sub,map_smul,p₁,p₂,smul_zero,zero_sub,neg_inj] at q
    exact q.symm
  rw [swap₂,swap₁ f.B f.A,_root_.neg_neg,swap₃,cy,vsub,vadd,on₁,on₂,zero_add,sub_zero,
      swap₃ f.A f.B f.Y,_root_.neg_neg,xy]
  exact f.nz

def Roof.turn (f : Roof) : Roof :=
  ⟨f.B,f.C,f.D,f.A,f.Y,f.Z,f.W,f.X,
    f.b-f.k,f.c-f.k,f.d-f.k,f.a-f.k,-f.k,
    f.ib,f.ic,f.id',f.ia,by simpa using f.hb,by simpa using f.hc,by simpa using f.hd,by simpa using f.ha,
    f.top.symm.trans (add_comm _ _),f.yz,by simpa using f.zw,f.wx,by simpa using f.xy,f.turn_nz⟩

variable {p : Positions} {o : Space} {Ω : Set Space}
structure Heading (p : Positions) (o : Space) (Ω : Set Space) where
  frame : Picture p o Ω
  f : Roof
  sign : f.k ≤ 0
  l : FormH
  lvl : Level f l
  pos : 0 < l (hom o)
  matchP : Matches f (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4)

lemma orient_top (h : Picture p o Ω) (op : TopOpen p o Ω) :
    Nonempty (Heading p o Ω) ∨ Nonempty (Heading (quarter p) o Ω) := by
  obtain ⟨l,s,tx⟩ := op
  obtain ⟨f,pf,lv⟩ := normalize h.upper.toDeck _ s tx (h.good.2.1 0)
  rcases le_total f.k 0 with le|le
  · exact .inl ⟨⟨h,f,le,l,lv,s.pos,pf⟩⟩
  · have y : l f.Y = 1 := by
      have t := congrArg l f.xy
      simp only [map_sub,map_smul,lv.a0,lv.b0,smul_zero,lv.x1,zero_sub,neg_inj] at t
      exact t.symm
    exact .inr ⟨⟨h.quarter_eq.1,f.turn,neg_nonpos.mpr le,l,
      ⟨lv.b0,pf.c'.zero s.c0,lv.a0,y⟩,s.pos,
      ⟨pf.b',pf.c',pf.d',pf.a',pf.y',pf.z',pf.w',pf.x'⟩⟩⟩

lemma choose_top (h : Picture p o Ω) (op : TopOpen p o Ω) :
    ∃ t, outside t o = outside p o ∧ Nonempty (Heading t o Ω) ∧
      (BottomOpen p o Ω → BottomOpen t o Ω) := by
  rcases orient_top h op with a|b
  · exact ⟨p,rfl,a,id⟩
  · refine ⟨quarter p,h.quarter_eq.2,b,?_⟩
    rintro ⟨l,s,x⟩
    exact ⟨l,⟨s.pos,s.b0,s.c0,s.d0,s.a0,s.nonneg⟩,Diag.pos h.lower.xy l s.a0 s.b0 x⟩

lemma Heading.setup (d : Heading p o Ω) {α β : ℝ} (a : 0 < α) (b : 0 < β) :
    ∃ h : Motor p o d.f, (1+h.g.q)*α = (1+h.g.r)*β := by
  have t := d.frame
  have v := t.points
  obtain ⟨g,hg⟩ := strides d.f d.sign a b
  obtain ⟨m,s⟩ := t.upper.side
  obtain ⟨r,w⟩ := t.upper.other
  obtain ⟨n,hn⟩ := light d.matchP g.toSteps s w (v 3) (v 2) (v 11) (v 10) (v 9) (v 8)
      t.lower.toDeck.turn2
  obtain ⟨i,f1⟩ := t.support 1
  obtain ⟨j,f2⟩ := (t.tile 2).rot.rot.flip.support
  obtain ⟨k,hk⟩ := beam d.matchP g hn f1 f2 (v 3) (v 1) (v 11) (v 10) (v 9) (v 8)
  exact ⟨⟨g,k,d.l,d.matchP,d.lvl,d.pos,hk⟩,hg⟩

end
end HexMesh.Cone.Collar
