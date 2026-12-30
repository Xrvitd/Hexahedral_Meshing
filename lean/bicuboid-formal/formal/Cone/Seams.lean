import Cone.Healing

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Layout
variable (p : Params) (f : Frame4) (e : ℝ)


variable (u : Args)
lemma rescale (z : Test) (r b o : H) :
    z.tri r (u.m.val • b) (u.m.val • o) = z.tri ((1/u.m.val) • r) b o := by
  have v := z.tri_scale ((1/u.m.val) • r) b o u.m.pos
  rw [smul_smul,mul_one_div_cancel u.m.pos.ne',one_smul] at v
  exact v

lemma boundary_sum (h : (base f).Solid) (he : 0 < e) (hm : u.m.val=p.m) (z : Test) :
    cap p f e z + (block0 p f e (tint0 u) z - block1 p f e (tint1 u) z +
      block2 p f e (tint2 u) z) = (base f).coreCover u z - (outer p f).rim u z := by
  rw [heal,Axes.rim,Test.disk,rescale,rescale,Axes.coreCover]
  simp only [Frame4.disk,tint0,tint1,tint2,c00,c01,c10,c11,c20,c21,Scale.unit,
    Scale.prod,Scale.ratio,one_smul,hm]
  have ca (x : H) : (1/p.m) • (p.m • x) = x := by
    rw [smul_smul,one_div,inv_mul_cancel₀ p.mp.ne',one_smul]
  have cb (x : H) : (p.m*u.k.val) • ((1/p.m) • x) = u.k.val • x := by
    rw [smul_smul,show p.m*u.k.val*(1/p.m)=u.k.val by have m := p.mp;field_simp]
  have cc (x : H) : u.k.val • (p.m • x) = (p.m*u.k.val) • x := by rw [smul_smul,mul_comm]
  simp only [g00,g01,g10,g11,g20,g21,base,outer,ca,cb,cc,smul_smul p.m u.k.val]
  change _ = z.face f.a f.b f.c f.d + z.tri (u.z.val • f.c)
    ((p.m*u.k.val) • f.b) f.o - z.tri (u.z.val • f.c) (u.k.val • f.d) f.o +
    z.tri f.a (u.k.val • f.d) f.o -
    (z.face f.a (p.m • f.b) (outer p f).c (T p f) +
     z.tri ((1/p.m) • (outer p f).c) ((p.m*u.k.val) • f.b) f.o -
     z.tri ((1/p.m) • (outer p f).c) (u.s.val • T p f) f.o +
     z.tri f.a (u.s.val • T p f) f.o)
  unfold outer
  rw [← walls p f e h he z]
  ring

theorem unified (h : (base f).Solid) (t : (outer p f).Solid) (hm : u.m.val=p.m)
    (spin : (base f).turn = -(outer p f).turn) :
    Realizes 159 (fun z => (outer p f).turn * (outer p f).rim u z +
        (base f).turn * (base f).coreCover u z) := by
  obtain ⟨s,he,run⟩ := (small_pos.and (blocks p f h t (tint0 u) (tint1 u) (tint2 u))).exists
  apply ((cap_solid p f s h he).add run).pointwise
  intro z
  rw [←mul_add,boundary_sum p f s u h he hm,show sgn f.det=(base f).turn from rfl,spin]
  ring

end Layout

end
end HexMesh.Cone.Sweep

