import Cone.Light
namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive
set_option maxHeartbeats 1000000

def Alike (a b c d y x : Space) : Prop :=
  ∃ r s t u v : ℝ, hom a + s • hom c = r • hom b + t • hom d ∧
    hom a + u • hom y = r • hom b + v • hom x

lemma equalize {a b c d y x : H} {A B C D Y X : Space}
    (ha : Rep a A) (hb : Rep b B) (hc : Rep c C) (hd : Rep d D)
    (hy : Rep y Y) (hx : Rep x X)
    {p q i j r s u v : ℝ} (hp : 0 < p) (hr : 0 < r) (eq : p*s = q*r)
    (cap : p • a + i • c = q • b + j • d)
    (side : r • a + u • y = s • b + v • x) : Alike A B C D Y X := by
  have step {e f : H} {E F : Space} {k l m n : ℝ} (he : Rep e E) (hf : Rep f F)
      (hk : 0 < k) (h : k • a + m • e = l • b + n • f) :
      hom A + ((k*a 3)⁻¹*(m*e 3)) • hom E =
        ((k*a 3)⁻¹*(l*b 3)) • hom B + ((k*a 3)⁻¹*(n*f 3)) • hom F := by
    rw [ha.eq,hb.eq,he.eq,hf.eq,smul_smul,smul_smul,smul_smul,smul_smul] at h
    have z := congrArg (fun t : H => (k*a 3)⁻¹ • t) h
    simpa only [smul_add,smul_smul,inv_mul_cancel₀ (mul_pos hk ha.1).ne',one_smul] using z
  have first := step hc hd hp cap
  have second := step hy hx hr side
  have ratio : (p*a 3)⁻¹ * (q*b 3) = (r*a 3)⁻¹ * (s*b 3) := by
    have h := ha.1
    field_simp
    linarith only [congrArg (· * b 3) eq]
  rw [←ratio] at second
  exact ⟨_,_,_,_,_,first,second⟩

lemma Roof.tuned (f : Roof) (s : Steps f) (L : H)
    (he : 0 < f.E s L 3) (hf : 0 < f.F s L 3) (hg : 0 < f.G s L 3)
    (hj : 0 < f.J s L 3) (hx : 0 < f.MX s L 3) (hy : 0 < f.MY s L 3) :
    Alike (dropH (f.E s L)) (dropH (f.F s L)) (dropH (f.G s L))
      (dropH (f.J s L)) (dropH (f.MY s L)) (dropH (f.MX s L)) := by
  exact equalize ⟨he,rfl⟩ ⟨hf,rfl⟩ ⟨hg,rfl⟩ ⟨hj,rfl⟩ ⟨hy,rfl⟩ ⟨hx,rfl⟩
    s.kv (mul_pos f.ha (add_pos zero_lt_one (mul_pos f.hb s.hv))) s.tune.symm
    (f.roofEq s L) (f.panel s L).2

lemma Alike.map {a b c d y x : Space} (p : Alike a b c d y x) (T : H →ₗ[ℝ] H)
    (ha : 0 < T (hom a) 3) (hb : 0 < T (hom b) 3) (hc : 0 < T (hom c) 3)
    (hd : 0 < T (hom d) 3) (hy : 0 < T (hom y) 3) (hx : 0 < T (hom x) 3) :
    Alike (dropH (T (hom a))) (dropH (T (hom b))) (dropH (T (hom c)))
      (dropH (T (hom d))) (dropH (T (hom y))) (dropH (T (hom x))) := by
  obtain ⟨r,s,t,u,v,eq,eq'⟩ := p
  refine equalize ⟨ha,rfl⟩ ⟨hb,rfl⟩ ⟨hc,rfl⟩ ⟨hd,rfl⟩ ⟨hy,rfl⟩ ⟨hx,rfl⟩
    (q:=r) (s:=r) (i:=s) (j:=t) (u:=u) (v:=v) zero_lt_one zero_lt_one (by ring) ?_ ?_
  · simpa only [one_smul,map_add,map_smul] using congrArg T eq
  · simpa only [one_smul,map_add,map_smul] using congrArg T eq'

lemma topSame {p : Positions} (a : Alike (p 3) (p 2) (p 1) (p 0) (p 6) (p 7)) : Same p 0 1 := by
  obtain ⟨r,s,t,u,v,eq,eq'⟩ := a
  exact ⟨r,⟨s,t,eq⟩,⟨u,v,eq'⟩⟩

lemma bottomSame {p : Positions} (a : Alike (p 9) (p 8) (p 11) (p 10) (p 4) (p 5)) : Same p 6 7 := by
  obtain ⟨r,s,t,u,v,eq,eq'⟩ := a
  exact ⟨r,⟨s,t,eq⟩,⟨u,v,eq'⟩⟩

end
end HexMesh.Cone.Collar
