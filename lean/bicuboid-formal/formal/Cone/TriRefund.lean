import Cone.TriSeam

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

open Layout (tint0 tint1 tint2)
variable {r v z f : Frame4} {w : Dye} {u : Args}

lemma paid (g : Fit p.toInput r v z f) (h : Stitch r v f w u) (pf : (base f).Solid)
    (m : u.m=p.m) (e a b : ℝ) (t : Test) : p.fees r v f w u e a b t = 0 := by
  obtain ⟨ci,bi,zi⟩ := p.stitchWeights g h pf
  have t0 := p.pt
  have m0 := p.pm
  have ci' : w.c.val*p.s6.c = 1*p.sD.c := by
    simp only [s6,sD,Rate.c,tri]
    rw [show p.i/p.t+2*p.i/p.T-p.i/p.t=2*p.i/p.T by ring]
    rw [show w.c.val*(2*p.i/p.T)=2*(w.c.val*p.i)/p.T by ring,ci]
    ring
  have bi' : w.b.val*p.s6.b = u.k.val*p.sD.d := by
    simp only [s6,sD,tri]
    rw [←mul_div_assoc,bi]
    field_simp
  have zi' : w.c.val*p.s7.c=u.z.val*p.sr.a := by
    simp only [s7,sr,Rate.c,tri,zero_add,sub_zero]
    rw [←mul_div_assoc,zi]
    ring
  have k' : (p.m.val*u.k.val) • ((1/p.m.val) • f.d) = u.k.val • f.d := by
    rw [smul_smul,show p.m.val*u.k.val*(1/p.m.val)=u.k.val by field_simp]
  have q : (1/p.m.val) • (p.m.val • F f p.x p.y e) = (1:ℝ) • F f p.x p.y e := by
    rw [smul_smul,one_div,inv_mul_cancel₀ m0.ne']
  have se' : (1/p.m.val)*p.se.c=1*p.sG.c := by
    simp only [sG,se,Rate.c,tri]
    field_simp
    ring
  let l := up (p.L f e) f.o a
  let j := up (p.Q f e) f.o a
  let k := up (p.U f e) f.o a
  have ac := transport l b _ _ (h.a.trans (one_smul ℝ f.a).symm) ci'
  have ab := transport l b _ _ h.d bi'
  have cc := transport j b _ _ h.c zi'
  have cb := transport j b p.s7.b p.sr.d (h.d.trans k'.symm)
    (by simp [s7,sr,tri])
  have ef := transport k b _ _ q se'
  have step : p.se.d=p.sG.b := rfl
  simp only [fees,first,second,third,c20,c11,c10,tint0,tint1,tint2,Scale.unit,Scale.prod,
    Scale.ratio,m,g.ro,g.vo,g.rb,step]
  simp only [g20,g01,g10,g11]
  rw [ac,ab,cc,cb,ef]
  ring

theorem solve (g : Fit p.toInput r v z f) (h : Stitch r v f w u) (m : u.m=p.m)
    {σ : ℤ} (nz : σ ≠ 0) (pr : r.Pos) (pv : v.Pos) (pz : z.Pos) (pf : (base f).Solid)
    (r0 : sgn r.det=σ) (v0 : sgn v.det = -σ)
    (z0 : sgn z.det=σ) (f0 : sgn f.det = -σ) :
    Realizes 209 (fun t => σ * (r.disk w t-v.disk w t+
      z.disk (tint2 u) t-(base f).coreCover u t)) := by
  obtain ⟨e,k⟩ := (p.four g w u m nz pr pv pz pf r0 v0 z0 f0).exists
  obtain ⟨a,k⟩ := k.exists
  obtain ⟨b,k⟩ := k.exists
  apply k.pointwise
  intro t
  rw [p.paid g h pf m,add_zero]

end Tune

end
end HexMesh.Cone.Sweep.Trident

