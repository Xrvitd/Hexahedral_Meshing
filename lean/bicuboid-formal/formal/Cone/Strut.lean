import Cone.Ruling
namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
def Strut (a b : Space) (p : H) : Prop :=
  ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r • hom a - s • hom b = p

variable {a b c d y z : Space} {P A B L : H} {p : Positions} {o : Space} {f : Roof}

lemma Strut.rev (s : Strut a b P) : Strut b a (-P) := by
  obtain ⟨u,v,hu,hv,eq⟩ := s
  exact ⟨_,_,hv,hu,by rw [←eq,neg_sub]⟩

lemma Strut.alike (x : Strut a b P) (s : Strut d c P) (t : Strut z y P) :
    Alike a b c d y z := by
  obtain ⟨u,v,hu,_,eu⟩ := x
  obtain ⟨w,r,_,_,ew⟩ := s
  obtain ⟨k,h,_,_,ek⟩ := t
  exact equalize (Rep.unit a) (Rep.unit b) (Rep.unit c) (Rep.unit d) (Rep.unit y) (Rep.unit z)
    hu hu (q:=v) (s:=v) (i:=r) (j:=w) (u:=h) (v:=k) (mul_comm _ _)
    ((sub_eq_sub_iff_add_eq_add.mp (eu.trans ew.symm)).trans (add_comm _ _))
    ((sub_eq_sub_iff_add_eq_add.mp (eu.trans ek.symm)).trans (add_comm _ _))

lemma strut {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (eq : r • A - B = P)
    (a0 : Rep (A+t • (P+L)) a) (b0 : Rep (B+(r*t) • L) b) : Strut a b P := by
  have d := add_pos zero_lt_one (mul_pos hr ht)
  refine ⟨(1+r*t)⁻¹*(r*(A+t • (P+L)) 3),(1+r*t)⁻¹*(B+(r*t) • L) 3,
    mul_pos (inv_pos.mpr d) (mul_pos hr a0.1),mul_pos (inv_pos.mpr d) b0.1,?_⟩
  have e : r • (A+t • (P+L)) - (B+(r*t) • L) = (1+r*t) • P := by
    rw [smul_add,smul_smul,smul_add,add_smul,one_smul]
    rw [←eq];abel
  rw [←smul_smul,←smul_smul,←smul_smul _ _ (hom b),←smul_sub,←a0.eq,←b0.eq,e,
    smul_smul,inv_mul_cancel₀ d.ne',one_smul]

lemma Motor.longitudinal (h : Motor p o f) (z : Vault f h.g o h.l L) (zero : f.k = 0) :
    Alike (h.move L 4) (h.move L 0) (h.move L 1) (h.move L 5) (h.move L 3) (h.move L 7) := by
  have eq : f.Q = f.P := by rw [f.between,zero,zero_smul,add_zero]
  obtain ⟨x,_,v,w⟩ := h.waist z
  have a0 : Rep (h.g.E L) (h.move L 3) := ⟨z.e,rfl⟩
  have c0 : Rep (h.g.G L) (h.move L 1) := ⟨z.c,rfl⟩
  have d0 : Rep (h.g.K L) (h.move L 0) := ⟨z.d,rfl⟩
  have eqA : f.a • f.A - f.X = f.P := rfl
  have eqC : f.c • f.C - f.Z = f.P := eq
  have eqD : f.d • f.D - f.W = f.P := f.zw.symm.trans eq
  have a := strut (L:=L) (a:=h.move L 3) (b:=h.move L 7) f.ha h.g.pu eqA
  have c := strut (L:=L) (a:=h.move L 1) (b:=h.move L 5) f.hc h.g.pw eqC
  have d := strut (L:=L) (a:=h.move L 0) (b:=h.move L 4) f.hd h.g.pd eqD
  simp only [Glide.K,Glide.G,Glide.E,Glide.I,Glide.J,Glide.MX,Glide.MZ,Glide.MW,
    Glide.p,Glide.r,Glide.w,Glide.D,Glide.W,Glide.U,zero,zero_mul,sub_zero,one_smul,eq,mul_add] at x v w a0 c0 d0 a c d
  exact (d d0 w).rev.alike (c c0 v).rev (a a0 x).rev

lemma lower_axis (h : LowerPlan p o) (z : Room h.f h.s o h.l L) (zero : h.f.k = 0) :
    Same (turnBottom h L) 8 9 := by
  have eq : h.f.Q = h.f.P := by rw [h.f.between,zero,zero_smul,add_zero]
  obtain ⟨_,y,v,w⟩ := h.waist z
  have b0 : Rep (h.f.F h.s L) (turnBottom h L 8) := ⟨z.b,rfl⟩
  have c0 : Rep (h.f.G h.s L) (turnBottom h L 11) := ⟨z.c,rfl⟩
  have d0 : Rep (h.f.J h.s L) (turnBottom h L 10) := ⟨z.d,rfl⟩
  rw [Roof.F] at b0
  rw [Roof.G,eq] at c0
  rw [Roof.J,eq] at d0
  have x := strut h.f.hb h.s.hv (show h.f.b • h.f.B - h.f.Y = h.f.P from h.f.xy.symm) b0 (L:=L) y
  have z' := strut h.f.hc h.s.hv (show h.f.c • h.f.C - h.f.Z = h.f.P from eq) c0 (L:=L) v
  have u := strut h.f.hd h.s.hu (h.f.zw.symm.trans eq) d0 (L:=L) w
  obtain ⟨r,s,t,i,j,a,b⟩ := z'.alike u x
  exact ⟨r,⟨s,t,a⟩,⟨i,j,b⟩⟩
end
end HexMesh.Cone.Collar
