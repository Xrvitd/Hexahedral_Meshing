import Cone.Compass
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
variable {n m : FormH} {L : H} {p : Positions} {o : Space} {f : Roof}

lemma offset_corner {A T : H} {u v : ℝ} (hn : 0 < n L) (na : n A = u) (nt : n T = v)
    (hu : 0 < u) (hv : 0 < 1-v) (ha : 0 ≤ m A) (ht : 0 ≤ m T)
    (he : 0 < ((1-v) • A + u • (T+L)) 3) :
    0 ≤ carried n L m (hom (dropH ((1-v) • A + u • (T+L)))) := by
  have eq : (1-v) • A + u • (T+L) = push n L ((1-v) • A + u • T) := by
    rw [pushing,map_add,map_smul,map_smul,na,nt,smul_eq_mul,smul_eq_mul,
      show (1-v)*u+u*v=u by ring,smul_add,add_assoc]
  rw [hom_drop he,map_smul,smul_eq_mul]
  apply mul_nonneg (inv_pos.mpr he).le
  rw [eq,carried_push hn,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg hv.le ha) (mul_nonneg hu.le ht)

def Roof.trans (f : Roof) (T : H →ₗ[ℝ] H) (hT : LinearMap.det T ≠ 0) : Roof :=
  ⟨T f.A,T f.B,T f.C,T f.D,T f.X,T f.Y,T f.Z,T f.W,f.a,f.b,f.c,f.d,f.k,
    f.ha,f.hb,f.hc,f.hd,f.ia,f.ib,f.ic,f.id',
    by simpa only [map_add] using congrArg T f.top,
    by simpa only [map_sub,map_smul] using congrArg T f.xy,
    by simpa only [map_sub,map_smul] using congrArg T f.yz,
    by simpa only [map_sub,map_smul] using congrArg T f.zw,
    by simpa only [map_sub,map_smul] using congrArg T f.wx,
    by rw [vol_linear]; exact mul_ne_zero hT f.nz⟩
def Steps.trans (s : Steps f) (T : H →ₗ[ℝ] H) (hT : LinearMap.det T ≠ 0) : Steps (f.trans T hT) :=
  ⟨s.u,s.v,s.hu,s.hv,s.ku,s.kv,s.tune⟩

namespace Motor
variable (h : Motor p o f) (hl : Vault f h.g o h.l L)
include hl
lemma invert : LinearMap.det (push h.n L) ≠ 0 := by
  have e := height f.nz h.l h.level.a0 h.level.b0 h.level.d0
    (by rw [h.level.x1]; exact one_ne_zero) L
  rw [h.level.x1,one_mul] at e
  have nz : vol f.A f.B f.D L ≠ 0 := by
    rw [e];exact mul_ne_zero (zero_lt_one.trans hl.high).ne' f.nz
  rw [pin h.n nz]
  exact (add_pos zero_lt_one (hl.orig.pos h.illum.no)).ne'

lemma lit (m : FormH) (hm : ∀ u, 0 ≤ m (hom (p u)))
    (hp : m (hom (p 7)) = 0 ∨ m (hom (p 6)) = 0)
    (hq : m (hom (p 5)) = 0 ∨ m (hom (p 4)) = 0) :
    ∀ t ∈ range (h.move L), 0 ≤ carried h.n L m (hom t) := by
  have E := h.matched.a'.nn (hm 3)
  have F := h.matched.b'.nn (hm 2)
  have G := h.matched.c'.nn (hm 1)
  have J' := h.matched.d'.nn (hm 0)
  have p0 : 0 ≤ m f.P := by
    rcases hp with x0|y0
    · rw [Roof.P,map_sub,map_smul,h.matched.x'.zero x0,sub_zero,smul_eq_mul]
      exact mul_nonneg f.ha.le E
    · rw [Roof.P,f.xy,map_sub,map_smul,h.matched.y'.zero y0,sub_zero,smul_eq_mul]
      exact mul_nonneg f.hb.le F
  have q0 : 0 ≤ m f.Q := by
    rcases hq with z0|w0
    · rw [Roof.Q,map_sub,map_smul,h.matched.z'.zero z0,sub_zero,smul_eq_mul]
      exact mul_nonneg f.hc.le G
    · rw [Roof.Q,f.zw,map_sub,map_smul,h.matched.w'.zero w0,sub_zero,smul_eq_mul]
      exact mul_nonneg f.hd.le J'
  have hn := hl.orig.pos h.illum.no
  have aux (i : Id) (hi : 0 < h.n (hom (p i))) : 0 ≤ carried h.n L m (hom (h.land L (p i))) := by
    rw [land,carried_step hn m (pushed hl.orig.1 hi)]
    exact mul_nonneg (inv_pos.mpr (pushed hl.orig.1 hi)).le (hm i)
  rintro t ⟨i,rfl⟩
  fin_cases i
  · exact offset_corner hn h.illum.nd h.illum.nq h.g.pd h.g.rear J' q0 hl.d
  · exact offset_corner hn h.illum.nc h.illum.nq h.g.pw h.g.rear G q0 hl.c
  · exact offset_corner hn h.illum.nb h.illum.np h.g.pv h.g.front F p0 hl.b
  · exact offset_corner hn h.illum.na h.illum.np h.g.pu h.g.front E p0 hl.e
  · exact aux 4 h.nw
  · exact aux 5 h.nz
  · exact aux 6 h.ny
  · exact aux 7 h.nx
  · exact aux 8 h.illum.nr
  · exact aux 9 h.illum.nk
  · exact aux 10 h.illum.nj
  · exact aux 11 h.illum.ni

end Motor
end
end HexMesh.Cone.Collar
