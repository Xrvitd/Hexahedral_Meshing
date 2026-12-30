import Cone.Parallel

/-! A planar waist is automatically a strictly convex quad if one cap
has positive height above it. We do not use a generic-position assumption. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 1800000
namespace Roof
variable (f : Roof)

lemma xyw : vol f.X f.Y f.W f.A ≠ 0 := by
  have wy : f.Y = f.b • f.B - (f.a • f.A - f.X) := by rw [f.xy,sub_sub_cancel]
  have ww : f.W = (f.d-f.k) • f.D - ((f.a-f.k) • f.A - f.X) := by rw [←f.wx,sub_sub_cancel]
  rw [swap₃,ww,vsub,vmul,vsub,vmul,on₃,on₁,mul_zero,sub_zero,sub_zero,
      swap₂,swap₃ f.X f.A,wy,vsub,vmul,vsub,vmul,on₂,on₁,mul_zero,sub_zero,sub_zero,
      swap₃ f.X f.A,swap₁ f.X,swap₂ f.A f.X,swap₃ f.A f.B f.X]
  exact neg_ne_zero.mpr (mul_ne_zero f.id'.ne' (neg_ne_zero.mpr
    (neg_ne_zero.mpr (mul_ne_zero f.hb.ne' (by simpa using f.nz)))))

lemma flat_waist (flat : vol f.X f.Y f.W f.Z = 0) : Diag f.X f.Y f.Z f.W := by
  let r := f.d*f.b*(f.c-f.k)
  let s := f.a*f.c*(f.d-f.k)
  let t := f.a*f.b*(f.d-f.k)
  let u := f.a*f.b*(f.c-f.k)
  have xa : f.X = f.a • f.A - f.P := (sub_sub_cancel _ _).symm
  have yb : f.Y = f.b • f.B - f.P := by rw [P,f.xy,sub_sub_cancel]
  have zc : f.Z = f.c • f.C - f.Q := (sub_sub_cancel _ _).symm
  have wd : f.W = f.d • f.D - f.Q := by rw [Q,f.zw,sub_sub_cancel]
  have eq : r • f.X + t • f.Z = s • f.Y + u • f.W + (s+u-r-t) • f.P := by
    rw [xa,yb,zc,wd,f.between]
    funext i
    have x := congrFun f.top i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,r,s,t,u] at x ⊢
    linear_combination f.a*f.b*(f.d-f.k)*f.c*x
  have np : plane f.X f.Y f.W f.P ≠ 0 := by
    rw [P,map_sub,map_smul,p₁,sub_zero,smul_eq_mul]
    exact mul_ne_zero f.ha.ne' f.xyw
  have dg : plane f.X f.Y f.W f.Z = 0 := flat
  have q := congrArg (plane f.X f.Y f.W) eq
  simp only [map_add,map_smul,p₁,p₂,p₃,dg,mul_zero,zero_add,smul_eq_mul] at q
  have z := (mul_eq_zero.mp q.symm).resolve_right np
  rw [z,zero_smul,add_zero] at eq
  exact ⟨r,s,t,u,mul_pos (mul_pos f.hd f.hb) f.ic,mul_pos (mul_pos f.ha f.hc) f.id',
    mul_pos (mul_pos f.ha f.hb) f.id',mul_pos (mul_pos f.ha f.hb) f.ic,eq⟩
end Roof

variable {p : Positions} {o : Space} {Ω : Set Space}
def Planar (p : Positions) := orient (p 4) (p 5) (p 6) (p 7) = 0

lemma plate (h : Picture p o Ω) (top : TopOpen p o Ω) (flat : Planar p) :
    D (p 7) (p 6) (p 5) (p 4) := by
  obtain ⟨l,s,x⟩ := top
  obtain ⟨f,m,_⟩ := normalize h.upper.toDeck l s x (h.good.2.1 0)
  have e : vol (hom (p 7)) (hom (p 6)) (hom (p 4)) (hom (p 5)) = 0 := by
    unfold Planar orient at flat
    rw [swap₁,swap₂,swap₁,swap₃,swap₂,flat];ring
  have z : vol f.X f.Y f.W f.Z = 0 := by
    rw [m.x'.eq,m.y'.eq,m.w'.eq,m.z'.eq,vol_scale,e,mul_zero]
  have a := (f.flat_waist z).dropped m.x'.1 m.y'.1 m.z'.1 m.w'.1
  rw [m.x'.2,m.y'.2,m.z'.2,m.w'.2] at a
  exact a
end
end HexMesh.Cone.Collar
