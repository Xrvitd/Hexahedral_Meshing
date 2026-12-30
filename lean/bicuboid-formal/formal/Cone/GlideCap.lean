import Cone.Glide
namespace HexMesh.Cone.Collar.Glide
noncomputable section
set_option maxHeartbeats 1700000

private lemma expand_det (n : FormH) (A B D H L : HexMesh.Cone.H)
    (nz : vol A B D H ≠ 0) {i : ℝ} (hi : 0 < i) :
    vol (i • A + n A • H) (i • B + n B • H) (i • D + n D • H) L =
      i^2 * ((i+n H)*vol A B D L - n L*vol A B D H) := by
  let m := i⁻¹ • n
  have eq (T : HexMesh.Cone.H) : i • T + n T • H = i • push m H T := by
    rw [pushing,smul_add,smul_smul]
    simp only [m,LinearMap.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hi.ne',one_mul]
  rw [eq,eq,eq,←one_smul ℝ L,vol_scale,pivot m nz L]
  simp only [m,LinearMap.smul_apply,smul_eq_mul,one_smul]
  field_simp

variable {f : Roof} (g : Glide f) (L : H)
theorem cap (n : FormH)
    (na : n f.A = g.U) (nb : n f.B = g.V) (nd : n f.D = g.D)
    (np : n f.P = f.k*g.s) (nl : 0 < n L) {t : ℝ}
    (ht : 1 < t) (eq : vol f.A f.B f.D L = t * vol f.A f.B f.D f.X) :
    Rise f.A f.B f.C f.D (g.E L) (g.F L) (g.G L) (g.K L) L := by
  have cross : vol f.A f.B f.D (f.P+L) = (t-1)*vol f.A f.B f.D f.X := by
    rw [Roof.P,vadd,vsub,vmul,on₁,eq]; ring
  have pos := sub_pos.mpr ht
  have v0 : vol f.A f.B f.D (f.P+L) ≠ 0 := by rw [cross]; exact mul_ne_zero pos.ne' f.nz
  have ip : 0 < g.I := g.front
  have jp : 0 < g.J := g.rear
  have tp := zero_lt_one.trans ht
  refine ⟨Diag.unit f.top,⟨_,_,_,_,mul_pos jp g.kv,mul_pos jp g.ku,
      mul_pos ip g.ku,mul_pos ip g.kv,g.roofEq L⟩,(g.panel L).1.ab,
      (g.side L).1.ab,(g.back L).ab,(g.left L).ab,?_,?_⟩
  · rw [E,vadd,vmul,on₁,mul_zero,zero_add,vmul,cross,eq,sgn_mul,sgn_pos g.pu,one_mul,
        sgn_mul,sgn_pos pos,one_mul,sgn_mul,sgn_pos tp,one_mul]
  · let R := g.I • f.D + g.D • (f.P+L)
    have rel : g.I • g.K L = (1+f.k*g.u) • R + (-f.k*g.D) • g.E L := by
      rw [K,E,f.between]
      unfold R U D I J
      funext i; simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]; ring
    have term : vol (g.E L) (g.F L) R L =
        g.I^2 * ((t+n L)*vol f.A f.B f.D f.X) := by
      have w := expand_det n _ _ _ _ L v0 ip
      rw [na,nb,nd,cross,eq,map_add,np] at w
      refine w.trans ?_
      unfold I;ring
    have final_eq : g.I*vol (g.E L) (g.F L) (g.K L) L =
        (1+f.k*g.u)*vol (g.E L) (g.F L) R L := by
      have aux : vol (g.E L) (g.F L) (g.I • g.K L) L =
          g.I * vol (g.E L) (g.F L) (g.K L) L := by
        rw [swap₃,vmul,swap₃ _ _ (g.K L)]; ring
      rw [←aux,rel,scalarV]
    have s := congrArg sgn final_eq
    rw [term,sgn_mul,sgn_pos ip,one_mul,sgn_mul,sgn_pos g.ku,one_mul,sgn_mul,sgn_pos (pow_pos ip 2),
        one_mul,sgn_mul,sgn_pos (add_pos tp nl),one_mul] at s
    rw [eq,sgn_mul,sgn_pos tp,one_mul]; exact s
end
end HexMesh.Cone.Collar.Glide
