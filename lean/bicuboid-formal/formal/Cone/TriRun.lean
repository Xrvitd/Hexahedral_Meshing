import Cone.TriDuo

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

open Layout (tint0 tint1 tint2)

variable {r v z f : Frame4} {σ : ℤ}
def fees (r v f : Frame4) (w : Dye) (u : Args) (e a b : ℝ) (t : Test) :=
  -(hole r (p.L f e) p.s6 skip1 w a b t) +
    hole v (p.Q f e) p.s7 skip1 w a b t +
    hole (g20 p.m f p.x p.y e) (p.U f e) p.se skip2 (tint2 u) a b t -
    hole (g01 p.m f p.x p.y e) (p.Q f e) p.sr skip3 (tint0 u) a b t +
    hole (g11 p.m f p.x p.y e) (p.U f e) p.sG skip1 (tint1 u) a b t -
    hole (g10 p.m f p.x p.y e) (p.L f e) p.sD skip2 (tint1 u) a b t

theorem four (g : Fit p.toInput r v z f) (w : Dye) (u : Args) (m : u.m=p.m)
    (nz : σ ≠ 0) (pr : r.Pos) (pv : v.Pos) (pz : z.Pos) (pf : (base f).Solid)
    (r0 : sgn r.det=σ) (v0 : sgn v.det = -σ)
    (z0 : sgn z.det=σ) (f0 : sgn f.det = -σ) :
    ∀ᶠ e in tiny, ∀ᶠ a : ℝ in atTop, ∀ᶠ b in tiny,
    Realizes 209 (fun t => σ * (r.disk w t-v.disk w t+
      z.disk (tint2 u) t-(base f).coreCover u t+p.fees r v f w u e a b t)) := by
  filter_upwards [small_pos,p.bottom,p.westSigns,p.front,p.roofSigns,p.hinge]
    with e he cb cw cf cg cd
  obtain ⟨⟨s6',ac6⟩,s7'⟩ := cb
  obtain ⟨w9,ac9,sr'⟩ := cw
  obtain ⟨⟨w8,ac8⟩,se'⟩ := cf
  obtain ⟨sG',acG⟩ := cg
  obtain ⟨⟨x6',y6'⟩,x7',y7'⟩ := p.bottomCoords e g
  have B := duo w nz
     (show Trial r (p.L f e) (p.Q f e) p.s6 skip1 σ from
       ⟨pr,r0,p.nn6,_,_,_,p.pi,x6',y6',s6'⟩)
     (show Trial v (p.Q f e) (p.L f e) p.s7 skip1 (-σ) from
       ⟨pv,v0,p.nn7,_,_,_,mul_pos p.pn p.pi,x7',y7',s7'⟩)
     g.ra.symm g.rb.symm (g.ro.trans g.vo.symm) (div_pos p.ph p.pi) (p.bottomStep e g)
     ⟨_,_,_,p.pi,x6',y6',ac6⟩
  obtain ⟨a0,a1,a2,a3,a4⟩ := frames_pos p.m f p.x p.y e pf p.px p.py he
  have mm := p.pm
  have xx := p.px
  have yy := p.py
  have n := neg_ne_zero.mpr nz
  have d0 : sgn (g00 f p.x p.y e).det = -σ := by
    rw [det00,sgn_mul,sgn_pos (add_pos xx he),one_mul,f0]
  have d1 : sgn (g01 p.m f p.x p.y e).det = - -σ := by
    rw [det01,sgn_mul,sgn_minus,sgn_pos (div_pos (add_pos xx yy) mm),neg_one_mul,f0]
  have d2 : sgn (g10 p.m f p.x p.y e).det = - -σ := by
    rw [det10,sgn_mul,sgn_minus,sgn_pos (mul_pos mm yy),neg_one_mul,f0]
  have d3 : sgn (g11 p.m f p.x p.y e).det = -σ := by
    rw [det11,sgn_mul,sgn_pos (by positivity : 0 < p.m.val*(p.x+e)+p.y+1),one_mul,f0]
  have d4 : sgn (g20 p.m f p.x p.y e).det = -σ := by
    rw [det20,sgn_mul,sgn_pos (mul_pos (pow_pos mm 2) he),one_mul,f0]
  obtain ⟨s9,h9,r9⟩ := solo a0 d0 (mul_pos mm (add_pos xx he))
    (p.coordsx9 f e) (p.coordsy9 f e) w9 ac9
  have W := duo (tint0 u) n h9
    (show Trial _ _ _ p.sr skip3 (- -σ) from
      ⟨a1,d1,p.nnr,_,_,_,add_pos xx yy,p.coordsxr f e,p.coordsyr f e,sr'⟩)
    rfl rfl rfl p.ps (p.rearStep f e) r9
  obtain ⟨⟨x8',y8'⟩,xe',ye'⟩ := p.frontCoords e g he
  obtain ⟨s8,h8,r8⟩ := solo pz z0 (p.pd8 e he) x8' y8' w8 ac8
  have F8 := duo (tint2 u) nz h8
    (show Trial _ _ _ p.se skip2 (-σ) from
      ⟨a4,d4,p.nne,_,_,_,p.pd8 e he,xe',ye',se'⟩)
    g.za g.zb g.zo (p.step_pos e he) (p.frontStep f e z) r8
  have pos : 0 < p.dG e := by unfold dG; positivity
  have step : 0 < p.k e := add_pos p.pk (mul_pos mm he)
  have H := duo (tint1 u) n
    (show Trial _ _ _ p.sG skip1 (-σ) from
      ⟨a3,d3,p.nnG,_,_,_,pos,p.coordsxG f e,p.coordsyG f e,sG'⟩)
    (show Trial _ _ _ p.sD skip2 (- -σ) from
      ⟨a2,d2,p.nnD,_,_,_,p.pdD,p.coordsxD f e,p.coordsyD f e,cd⟩)
    rfl rfl rfl step (p.roofStep f e) ⟨_,_,_,pos,p.coordsxG f e,p.coordsyG f e,acG⟩
  filter_upwards [B,F8,W,H] with a q0 q1 q2 q3
  filter_upwards [q0,q1,q2,q3] with b h0 h1 h2 h3
  have h4 := cap_solid p.m f p.x p.y e pf xx yy he
  apply ((((h0.add h1).add h2).add h3).add h4).pointwise
  intro t
  have q := peeled p.m f p.x p.y e u pf xx yy he m t
  simp only [fees,uncut_hole,f0]
  linear_combination -σ*q

end Tune

end
end HexMesh.Cone.Sweep.Trident

