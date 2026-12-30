import Cone.OneAxis

namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

/-- Compare the two longitudinal fractions using only their six points. -/
def Ahead (a b c d y x : Space) : Prop :=
  ∃ r s t q u v : ℝ, r < q ∧ hom a + s • hom c = r • hom b + t • hom d ∧
    hom a + u • hom y = q • hom b + v • hom x

lemma compare_coeff {a b c d y x : H} {A B C D Y X : Space}
    (ha : Rep a A) (hb : Rep b B) (hc : Rep c C) (hd : Rep d D)
    (hy : Rep y Y) (hx : Rep x X)
    {p q i j r s u v : ℝ} (hp : 0 < p) (hr : 0 < r) (eq : q*r < p*s)
    (cap : p • a + i • c = q • b + j • d)
    (side : r • a + u • y = s • b + v • x) : Ahead A B C D Y X := by
  have step {e f : H} {E F : Space} {k l m n : ℝ} (he : Rep e E) (hf : Rep f F)
      (hk : 0 < k) (h : k • a + m • e = l • b + n • f) :
      hom A + ((k*a 3)⁻¹*(m*e 3)) • hom E =
        ((k*a 3)⁻¹*(l*b 3)) • hom B + ((k*a 3)⁻¹*(n*f 3)) • hom F := by
    rw [ha.eq,hb.eq,he.eq,hf.eq,smul_smul,smul_smul,smul_smul,smul_smul] at h
    have z := congrArg (fun t : H => (k*a 3)⁻¹ • t) h
    simpa only [smul_add,smul_smul,inv_mul_cancel₀ (mul_pos hk ha.1).ne',one_smul] using z
  refine ⟨_,_,_,_,_,_,?_,step hc hd hp cap,step hy hx hr side⟩
  rw [inv_mul_eq_div,inv_mul_eq_div,div_lt_div_iff₀ (mul_pos hp ha.1) (mul_pos hr ha.1)]
  convert mul_lt_mul_of_pos_right eq (mul_pos hb.1 ha.1) using 1 <;> ring

lemma Ahead.map {a b c d y x : Space} (p : Ahead a b c d y x) (T : H →ₗ[ℝ] H)
    (ha : 0 < T (hom a) 3) (hb : 0 < T (hom b) 3) (hc : 0 < T (hom c) 3)
    (hd : 0 < T (hom d) 3) (hy : 0 < T (hom y) 3) (hx : 0 < T (hom x) 3) :
    Ahead (dropH (T (hom a))) (dropH (T (hom b))) (dropH (T (hom c)))
      (dropH (T (hom d))) (dropH (T (hom y))) (dropH (T (hom x))) := by
  obtain ⟨r,s,t,q,u,v,lt,eq,eq'⟩ := p
  refine compare_coeff ⟨ha,rfl⟩ ⟨hb,rfl⟩ ⟨hc,rfl⟩ ⟨hd,rfl⟩ ⟨hy,rfl⟩ ⟨hx,rfl⟩
    (q:=r) (s:=q) (i:=s) (j:=t) (u:=u) (v:=v) zero_lt_one zero_lt_one (by simpa using lt) ?_ ?_
  · simpa only [one_smul,map_add,map_smul] using congrArg T eq
  · simpa only [one_smul,map_add,map_smul] using congrArg T eq'

variable {p : Positions} {o : Space} {f : Roof} {L : H}

lemma Glide.rear_eq (g : Glide f) (L : H) :
    (g.J*(1+g.r)) • g.MW L + (f.c*(1+g.w)) • g.G L =
    (f.d*(1+g.r)) • g.K L + (g.J*(1+g.w)) • g.MZ L := by
  rw [g.third,g.fourth,add_comm]
  exact (skid (L:=L) f.hc f.hd g.pw g.pd g.pr g.pw' g.rear f.zw
    (by unfold r W;ring) (by unfold w D;ring)).2
lemma Glide.left_eq (g : Glide f) (L : H) :
    ((1+f.k*g.u)*(1+g.p)) • g.MW L + ((f.a-f.k)*(1+g.w)) • g.E L =
    ((f.d-f.k)*(1+g.p)) • g.K L + ((1+f.k*g.u)*(1+g.w)) • g.MX L := by
  rw [g.fourth,g.first,add_comm]
  exact (skid (L:=L) f.id' f.ia g.pd g.pu g.pw' g.pp g.ku f.wx
    (by unfold w D;ring) (by unfold p U;ring)).2.symm

lemma Motor.ahead (h : Motor p o f) (z : Vault f h.g o h.l L) (neg : f.k < 0) :
    Ahead (h.move L 4) (h.move L 0) (h.move L 1) (h.move L 5) (h.move L 3) (h.move L 7) := by
  obtain ⟨x,_,v,w⟩ := h.waist z
  have a0 : Rep (h.g.E L) (h.move L 3) := ⟨z.e,rfl⟩
  have c0 : Rep (h.g.G L) (h.move L 1) := ⟨z.c,rfl⟩
  have d0 : Rep (h.g.K L) (h.move L 0) := ⟨z.d,rfl⟩
  have r := add_pos zero_lt_one h.g.pr
  have b := add_pos zero_lt_one h.g.pp
  refine compare_coeff w d0 c0 v a0 x (mul_pos h.g.rear r) (mul_pos h.g.ku b)
    ?_ (h.g.rear_eq L) (h.g.left_eq L)
  have l : f.d*(1+f.k*h.g.u) < h.g.J*(f.d-f.k) := by
    have u := mul_neg_of_neg_of_pos neg h.g.hu
    have t := mul_nonpos_of_nonpos_of_nonneg neg.le h.g.ht
    unfold Glide.J
    linarith only [mul_neg_of_pos_of_neg f.hd u,neg,mul_nonpos_of_nonpos_of_nonneg t f.id'.le]
  unfold Glide.J at l
  convert mul_lt_mul_of_pos_right l (mul_pos r b) using 1 <;> ring
end
end HexMesh.Cone.Collar
