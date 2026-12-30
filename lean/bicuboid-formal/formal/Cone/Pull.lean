import Cone.Mantle
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 1300000

/-- The linear form on a plane after the first projective motion. -/
def carried (n : FormH) (L : H) (m : FormH) : FormH :=
  m - (m L / (1+n L)) • n

variable {n m : FormH} {L : H} {a b c d o x y z w i j k r : Space} {Ω : Set Space}

lemma carried_push (hn : 0 < n L) (m : FormH) (x : H) :
    carried n L m (push n L x) = m x := by
  have nz := add_pos zero_lt_one hn
  simp only [carried,LinearMap.sub_apply,LinearMap.smul_apply,pushing,map_add,map_smul,smul_eq_mul]
  field_simp
  ring

lemma carried_step (hn : 0 < n L) (m : FormH) (h : 0 < push n L (hom a) 3) :
    carried n L m (hom (stepAt n L a)) = (push n L (hom a) 3)⁻¹*m (hom a) := by
  rw [stepAt,hom_drop h,map_smul,smul_eq_mul,carried_push hn]

lemma carried_apex (p : Rep L o) (pn : 0 < n (hom o)) (pm : 0 < m (hom o)) :
    0 < carried n L m (hom o) := by
  have h := p.pos pn
  have t := add_pos zero_lt_one h
  have e : carried n L m L = m L / (1+n L) := by
    simp only [carried,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    field_simp
    ring
  exact p.from_pos (e.symm ▸ div_pos (p.pos pm) t)

lemma Support.move {S : Set Space} (q : Support Ω o a b c d m) (ho : Rep L o)
    (no : 0 < n (hom o)) (ha : 0 < n (hom a)) (hb : 0 < n (hom b))
    (hc : 0 < n (hom c)) (hd : 0 < n (hom d))
    (hs : ∀ t ∈ S, 0 ≤ carried n L m (hom t)) :
    Support S o (stepAt n L a) (stepAt n L b) (stepAt n L c) (stepAt n L d) (carried n L m) :=
  ⟨carried_apex ho no q.pos,
    by rw [carried_step (ho.pos no) m (pushed ho.1 ha),q.a0,mul_zero],
    by rw [carried_step (ho.pos no) m (pushed ho.1 hb),q.b0,mul_zero],
    by rw [carried_step (ho.pos no) m (pushed ho.1 hc),q.c0,mul_zero],
    by rw [carried_step (ho.pos no) m (pushed ho.1 hd),q.d0,mul_zero],hs⟩

lemma carried_corner {A T : H} {u : ℝ} (hn : 0 < n L) (na : n A = u) (nt : n T = 0)
    (hu : 0 < u) (ha : 0 ≤ m A) (ht : 0 ≤ m T) (he : 0 < (A + u • (T+L)) 3) :
    0 ≤ carried n L m (hom (dropH (A + u • (T+L)))) := by
  have eq : A + u • (T+L) = push n L (A+u • T) := by
    rw [pushing,map_add,map_smul,nt,smul_zero,add_zero,na,smul_add]; abel
  rw [hom_drop he,map_smul,smul_eq_mul]
  apply mul_nonneg (inv_pos.mpr he).le
  rw [eq,carried_push hn,map_add,map_smul,smul_eq_mul]
  exact add_nonneg ha (mul_nonneg hu.le ht)

variable {p : Positions} (h : UpperPlan p o) (hl : Room h.f h.s o h.l L)
include hl
lemma lit_new (m : FormH) (hm : ∀ u, 0 ≤ m (hom (p u)))
    (hp : m (hom (p 7)) = 0 ∨ m (hom (p 6)) = 0)
    (hq : m (hom (p 5)) = 0 ∨ m (hom (p 4)) = 0) :
    ∀ t ∈ range (turnTop h L), 0 ≤ carried h.n L m (hom t) := by
  have E := h.matched.a'.nn (hm 3)
  have F := h.matched.b'.nn (hm 2)
  have G := h.matched.c'.nn (hm 1)
  have J' := h.matched.d'.nn (hm 0)
  have p0 : 0 ≤ m h.f.P := by
    rcases hp with x0|y0
    · rw [Roof.P,map_sub,map_smul,h.matched.x'.zero x0,sub_zero,smul_eq_mul]
      exact mul_nonneg h.f.ha.le E
    · rw [Roof.P,h.f.xy,map_sub,map_smul,h.matched.y'.zero y0,sub_zero,smul_eq_mul]
      exact mul_nonneg h.f.hb.le F
  have q0 : 0 ≤ m h.f.Q := by
    rcases hq with z0|w0
    · rw [Roof.Q,map_sub,map_smul,h.matched.z'.zero z0,sub_zero,smul_eq_mul]
      exact mul_nonneg h.f.hc.le G
    · rw [Roof.Q,h.f.zw,map_sub,map_smul,h.matched.w'.zero w0,sub_zero,smul_eq_mul]
      exact mul_nonneg h.f.hd.le J'
  have hn := hl.orig.pos h.light.no
  have aux (i : Id) (hi : 0 < h.n (hom (p i))) : 0 ≤ carried h.n L m (hom (h.land L (p i))) := by
    rw [Plan.land,carried_step hn m (pushed hl.orig.1 hi)]
    exact mul_nonneg (inv_pos.mpr (pushed hl.orig.1 hi)).le (hm i)
  rintro t ⟨i,rfl⟩
  fin_cases i
  · exact carried_corner hn h.light.nd h.light.nq h.s.hu J' q0 hl.d
  · exact carried_corner hn h.light.nc h.light.nq h.s.hv G q0 hl.c
  · exact carried_corner hn h.light.nb h.light.np h.s.hv F p0 hl.b
  · exact carried_corner hn h.light.na h.light.np h.s.hu E p0 hl.e
  · exact aux 4 h.nw
  · exact aux 5 h.nz
  · exact aux 6 h.ny
  · exact aux 7 h.nx
  · exact aux 8 h.light.nr
  · exact aux 9 h.light.nk
  · exact aux 10 h.light.nj
  · exact aux 11 h.light.ni

end
end HexMesh.Cone.Collar
