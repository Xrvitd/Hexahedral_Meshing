import Cone.GlideCap
namespace HexMesh.Cone.Collar
noncomputable section
open Set
set_option maxHeartbeats 2000000

structure Beam (f : Roof) (g : Glide f) (o i j k r : Space) (n : FormH) : Prop where
  na : n f.A = g.U
  nb : n f.B = g.V
  nc : n f.C = g.W
  nd : n f.D = g.D
  np : n f.P = f.k*g.s
  nq : n f.Q = f.k*g.t
  no : 0 < n (hom o)
  ni : 0 < n (hom i)
  nj : 0 < n (hom j)
  nk : 0 < n (hom k)
  nr : 0 < n (hom r)

variable {f : Roof} {g : Glide f} {o i j k r a b c d x y z w : Space} {n : FormH}
lemma Beam.nx (h : Beam f g o i j k r n) : n f.X = g.p := by
  have e := h.np
  rw [Roof.P,map_sub,map_smul,h.na,smul_eq_mul] at e
  unfold Glide.p; unfold Glide.U at e
  linarith
lemma Beam.ny (h : Beam f g o i j k r n) : n f.Y = g.q := by
  have e := h.np
  rw [Roof.P,f.xy,map_sub,map_smul,h.nb,smul_eq_mul] at e
  unfold Glide.q; unfold Glide.V at e
  linarith
lemma Beam.nz (h : Beam f g o i j k r n) : n f.Z = g.r := by
  have e := h.nq
  rw [Roof.Q,map_sub,map_smul,h.nc,smul_eq_mul] at e
  unfold Glide.r; unfold Glide.W at e
  linarith
lemma Beam.nw (h : Beam f g o i j k r n) : n f.W = g.w := by
  have e := h.nq
  rw [Roof.Q,f.zw,map_sub,map_smul,h.nd,smul_eq_mul] at e
  unfold Glide.w; unfold Glide.D at e
  linarith

variable {Ω : Set Space} {l m : FormH}
lemma beam (p : Matches f a b c d x y z w) (g : Glide f)
    (h : Light f g.toSteps o i j k r n)
    (front : Support Ω o a b y x l) (back : Support Ω o c d w z m)
    (ha : a ∈ Ω) (hc : c ∈ Ω) (hi : i ∈ Ω) (hj : j ∈ Ω) (hk : k ∈ Ω) (hr : r ∈ Ω) :
    ∃ q, Beam f g o i j k r q := by
  have la := p.a'.zero front.a0
  have lb := p.b'.zero front.b0
  have lx := p.x'.zero front.d0
  have mc := p.c'.zero back.a0
  have md := p.d'.zero back.b0
  have mz := p.z'.zero back.d0
  have ld : l f.D = l f.C := by
    simpa only [map_add,la,lb,zero_add] using (congrArg l f.top).symm
  have mb : m f.B = m f.A := by
    simpa only [map_add,mc,md,add_zero] using (congrArg m f.top).symm
  have lp : l f.P = 0 := by simp [Roof.P,la,lx]
  have mq : m f.Q = 0 := by simp [Roof.Q,mc,mz]
  have lq : l f.Q = f.k * l f.C := by
    rw [f.between,map_add,lp,zero_add,map_smul,map_sub,ld,la,sub_zero,smul_eq_mul]
  have mp : m f.P = f.k * m f.A := by
    rw [f.between,map_add,map_smul,map_sub,md,smul_eq_mul] at mq
    linarith
  have lc : 0 < l f.C := by
    apply lt_of_le_of_ne (p.c'.nn (front.nonneg _ hc))
    intro e
    exact no_dark (f:=f) front.pos la lb (ld.trans e.symm) lx
  have ma : 0 < m f.A := by
    apply lt_of_le_of_ne (p.a'.nn (back.nonneg _ ha))
    intro e
    have mx : m f.X = 0 := by
      rw [Roof.P,map_sub,map_smul,e.symm,smul_zero,mul_zero] at mp
      linarith
    exact no_dark (f:=f) back.pos e.symm (mb.trans e.symm) md mx
  let α := g.s / m f.A
  let β := g.t / l f.C
  let q := n + α • m + β • l
  have plus (v : H) (hn : 0 < n v) (hm : 0 ≤ m v) (hl : 0 ≤ l v) : 0 < q v :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hn (mul_nonneg (div_nonneg g.hs ma.le) hm))
      (mul_nonneg (div_nonneg g.ht lc.le) hl)
  have yes (x) (hx : x ∈ Ω) (hn : 0 < n (hom x)) : 0 < q (hom x) :=
    plus _ hn (back.nonneg _ hx) (front.nonneg _ hx)
  refine ⟨q,?_,?_,?_,?_,?_,?_,plus _ h.no back.pos.le front.pos.le,yes _ hi h.ni,
    yes _ hj h.nj,yes _ hk h.nk,yes _ hr h.nr⟩
  all_goals simp only [q,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h.na,h.nb,h.nc,
    h.nd,h.np,h.nq,la,lb,ld,mb,mc,md,lp,lq,mp,mq,mul_zero,add_zero,zero_add,α,β,Glide.U,
    Glide.V,Glide.W,Glide.D,div_mul_cancel₀ _ ma.ne',div_mul_cancel₀ _ lc.ne']
  all_goals field_simp
end
end HexMesh.Cone.Collar
