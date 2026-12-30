import Cone.Normalize

/-! The positive step on the opposite cap is the sum of two supporting
forms. Strict positivity at a lower vertex follows along one ordinary side,
even when two adjacent original panels happen to be coplanar. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Set
set_option maxHeartbeats 1300000

structure Light (f : Roof) (s : Steps f) (o i j k r : Space) (n : FormH) : Prop where
  na : n f.A = s.u
  nb : n f.B = s.v
  nc : n f.C = s.v
  nd : n f.D = s.u
  np : n f.P = 0
  nq : n f.Q = 0
  no : 0 < n (hom o)
  ni : 0 < n (hom i)
  nj : 0 < n (hom j)
  nk : 0 < n (hom k)
  nr : 0 < n (hom r)

namespace Light
variable {f : Roof} {s : Steps f} {o i j k r : Space} {n : FormH}
lemma nx (h : Light f s o i j k r n) : n f.X = f.a*s.u := by
  have eq := h.np
  rw [Roof.P,map_sub,map_smul,h.na,smul_eq_mul] at eq
  exact (sub_eq_zero.mp eq).symm
lemma ny (h : Light f s o i j k r n) : n f.Y = f.b*s.v := by
  have eq := h.np
  rw [Roof.P,f.xy,map_sub,map_smul,h.nb,smul_eq_mul] at eq
  exact (sub_eq_zero.mp eq).symm
lemma nz (h : Light f s o i j k r n) : n f.Z = f.c*s.v := by
  have eq := h.nq
  rw [Roof.Q,map_sub,map_smul,h.nc,smul_eq_mul] at eq
  exact (sub_eq_zero.mp eq).symm
lemma nw (h : Light f s o i j k r n) : n f.W = f.d*s.u := by
  have eq := h.nq
  rw [Roof.Q,f.zw,map_sub,map_smul,h.nd,smul_eq_mul] at eq
  exact (sub_eq_zero.mp eq).symm
end Light

variable {a b c d x y z w i j k r o : Space} {Ω : Set Space}
    {l m : FormH} {f : Roof}
lemma no_dark {L : FormH} (po : 0 < L (hom o))
    (z₁ : L f.A = 0) (z₂ : L f.B = 0) (z₃ : L f.D = 0) (z₄ : L f.X = 0) :
    False := by
  obtain ⟨u,v,t,s,e⟩ := expand4 f.nz (hom o)
  rw [e] at po
  simp only [map_add,map_smul,z₁,z₂,z₃,z₄,smul_zero,add_zero] at po
  exact lt_irrefl _ po

/-- Only the two side supports, the height of the chosen cap, and the
opposite cap's four corners are needed for this step. -/
lemma light (p : Matches f a b c d x y z w) (s : Steps f)
    (left : Support Ω o b c z y l) (right : Support Ω o d a x w m)
    (ha : a ∈ Ω) (hb : b ∈ Ω) (hi : i ∈ Ω) (hj : j ∈ Ω) (hk : k ∈ Ω) (hr : r ∈ Ω)
    (far : Deck i j k r x y z w) : ∃ n, Light f s o i j k r n := by
  have lb := p.b'.zero left.a0
  have lc := p.c'.zero left.b0
  have ly := p.y'.zero left.d0
  have lz := p.z'.zero left.c0
  have ma := p.a'.zero right.b0
  have md := p.d'.zero right.a0
  have mx := p.x'.zero right.c0
  have mw := p.w'.zero right.d0
  have ld : l f.D = l f.A := by
    have q := congrArg l f.top
    simpa only [map_add,lb,lc,add_zero,zero_add] using q.symm
  have mc : m f.C = m f.B := by
    have q := congrArg m f.top
    simpa only [map_add,ma,md,add_zero,zero_add] using q
  have lp : l f.P = 0 := by simp [Roof.P,f.xy,lb,ly]
  have lq : l f.Q = 0 := by simp [Roof.Q,lc,lz]
  have mp : m f.P = 0 := by simp [Roof.P,ma,mx]
  have mq : m f.Q = 0 := by simp [Roof.Q,f.zw,md,mw]
  have la : 0 < l f.A := by
    apply lt_of_le_of_ne (p.a'.nn (left.nonneg _ ha))
    intro eq
    have hx : l f.X = 0 := by simpa [Roof.P,←eq] using lp
    exact no_dark (f:=f) left.pos eq.symm lb (ld.trans eq.symm) hx
  have mb : 0 < m f.B := by
    apply lt_of_le_of_ne (p.b'.nn (right.nonneg _ hb))
    intro eq
    exact no_dark (f:=f) right.pos ma eq.symm md mx
  have lx : 0 < l (hom x) := by
    have e := lp
    rw [Roof.P,map_sub,map_smul,smul_eq_mul] at e
    have h := mul_pos f.ha la
    rw [sub_eq_zero.mp e,p.x'.eq,map_smul,smul_eq_mul] at h
    exact pos_of_mul_pos_right h p.x'.1.le
  have my : 0 < m (hom y) := by
    have e := mp
    rw [Roof.P,f.xy,map_sub,map_smul,smul_eq_mul] at e
    have h := mul_pos f.hb mb
    rw [sub_eq_zero.mp e,p.y'.eq,map_smul,smul_eq_mul] at h
    exact pos_of_mul_pos_right h p.y'.1.le
  have mz : 0 < m (hom z) := by
    have e := mq
    rw [Roof.Q,map_sub,map_smul,smul_eq_mul] at e
    have h := mul_pos f.hc (mc.symm ▸ mb : 0 < m f.C)
    rw [sub_eq_zero.mp e,p.z'.eq,map_smul,smul_eq_mul] at h
    exact pos_of_mul_pos_right h p.z'.1.le
  have lw : 0 < l (hom w) := by
    have e := lq
    rw [Roof.Q,f.zw,map_sub,map_smul,smul_eq_mul] at e
    have h := mul_pos f.hd (ld.symm ▸ la : 0 < l f.D)
    rw [sub_eq_zero.mp e,p.w'.eq,map_smul,smul_eq_mul] at h
    exact pos_of_mul_pos_right h p.w'.1.le
  let α := s.u/l f.A
  let β := s.v/m f.B
  have pa := div_pos s.hu la
  have pb := div_pos s.hv mb
  have li := far.xy.lit (left.nonneg _ hj) left.d0 lx
  have mj := far.xy.rev.lit (right.nonneg _ hi) right.c0 my
  have mk := far.zw.lit (right.nonneg _ hr) right.d0 mz
  have lr := far.zw.rev.lit (left.nonneg _ hk) left.c0 lw
  refine ⟨α • l + β • m,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,lb,lc,ld,ma,mc,md,
    lp,lq,mp,mq,mul_zero,add_zero,zero_add,α,β,div_mul_cancel₀ _ la.ne',div_mul_cancel₀ _ mb.ne']
  · exact add_pos (mul_pos pa left.pos) (mul_pos pb right.pos)
  · exact add_pos_of_pos_of_nonneg (mul_pos pa li) (mul_nonneg pb.le (right.nonneg _ hi))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg pa.le (left.nonneg _ hj)) (mul_pos pb mj)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg pa.le (left.nonneg _ hk)) (mul_pos pb mk)
  · exact add_pos_of_pos_of_nonneg (mul_pos pa lr) (mul_nonneg pb.le (right.nonneg _ hr))
end
end HexMesh.Cone.Collar
