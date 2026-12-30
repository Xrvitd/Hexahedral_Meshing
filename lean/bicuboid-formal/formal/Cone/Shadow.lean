import Cone.RingRays
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 1300000

variable {a b c d e f g h L : H}
lemma Ray.back (p : Ray a e L) : Ray e a (-L) := by
  obtain ⟨i,j,hi,hj,q⟩ := p
  exact ⟨j,i,hj,hi,by rw [q];abel⟩

lemma Ray.form (p : Ray a e L) : ∃ r t : ℝ, 0 < r ∧ e = r • a + t • L := by
  obtain ⟨i,j,hi,hj,q⟩ := p
  exact ⟨i⁻¹*j,i⁻¹,by positivity,by
    rw [←smul_smul,←smul_add,←q,smul_smul,inv_mul_cancel₀ hi.ne',one_smul]⟩

structure Shadow (a b e f L : H) where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ
  v : ℝ
  px : 0 < x
  py : 0 < y
  base : e = x • a + u • L
  tip : f = y • b + z • a + v • L

lemma Ray.shadow (p : Ray a e L) (m : Diag a b f e) : Nonempty (Shadow a b e f L) := by
  obtain ⟨x,u,px,hx⟩ := p.form
  obtain ⟨i,j,k,l,_,ph,pk,_,q⟩ := m
  refine ⟨⟨x,k⁻¹*j,k⁻¹*(l*x-i),u,k⁻¹*(l*u),px,by positivity,hx,?_⟩⟩
  have t := eq_sub_of_add_eq' q
  rw [←smul_smul,←smul_smul,←smul_smul k⁻¹,←smul_add,←smul_add,
    sub_smul,←smul_smul,←smul_smul]
  have eq : j • b + (l • (x • a) - i • a) + l • (u • L) = k • f := by
    rw [t,hx,smul_add];abel
  rw [eq,smul_smul,inv_mul_cancel₀ pk.ne',one_smul]

lemma Ray.off (p : Ray a e L) (m : plane a b d e ≠ 0) :
    plane a b d L ≠ 0 := by
  obtain ⟨_,_,_,q⟩ := p.form
  intro v
  apply m
  rw [q,map_add,map_smul,map_smul,p₁,v,smul_zero,smul_zero,zero_add]

lemma Shadow.pull (f₁ : Shadow a b e f L) (f₂ : Shadow d c h g L)
    (lo : Diag a b c d) (away : plane a b d L ≠ 0)
    {r s t : ℝ} (q : e + s • g = r • f + t • h) :
    (f₁.x-r*f₁.z) • a + (s*f₂.y) • c =
      (r*f₁.y) • b + (t*f₂.x-s*f₂.z) • d := by
  simp only [f₁.base,f₂.base,f₁.tip,f₂.tip] at q
  have v := congrArg (plane a b d) q
  have z : plane a b d c = 0 := lo.flat
  simp only [map_add,map_smul,p₁,p₂,p₃,z,smul_eq_mul,mul_zero,zero_add] at v
  have k : f₁.u+s*f₂.v = r*f₁.v+t*f₂.u := by
    apply mul_right_cancel₀ away
    linear_combination v
  funext i
  have e' := congrFun q i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e' ⊢
  linear_combination e' - L i*k
end
end HexMesh.Cone.Collar
