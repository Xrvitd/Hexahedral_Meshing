import Cone.Layer

/-! A positive motion of the upper ring. The two free offsets u and v
are chosen to make one specified joint projection possible. -/
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1600000

lemma pin {a b d p : H} (n : H →ₗ[ℝ] ℝ) (nz : vol a b d p ≠ 0) :
    LinearMap.det (push n p) = 1 + n p := by
  have t := vol_linear (push n p) a b d p
  rw [pushing,pushing,pushing,pushing,
    show p + n p • p = (1 + n p) • p by rw [add_smul,one_smul],vmul,vpush] at t
  exact mul_right_cancel₀ nz t.symm

lemma pivot {a b d p : H} (n : H →ₗ[ℝ] ℝ) (nz : vol a b d p ≠ 0) (l : H) :
    vol (push n p a) (push n p b) (push n p d) l =
      (1+n p) * vol a b d l - n l * vol a b d p := by
  have t := vol_linear (push n p) a b d l
  rw [pushing n p l,vadd,vmul,pin n nz] at t
  have g : vol (push n p a) (push n p b) (push n p d) p = vol a b d p :=
    vpush _ _ _ _ _ _ _
  rw [g] at t
  exact eq_sub_of_add_eq t

lemma scalarV (a b d o : H) (u v : ℝ) :
    vol a b (u • d + v • a) o = u * vol a b d o := by
  rw [swap₃,vadd,vmul,vmul,on₁,mul_zero,add_zero,swap₃ a b o]
  ring

lemma skid {A B X Y L : H} {r s u v p q k : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (eq : r • A - X = s • B - Y)
    (t : 1+p=k+r*u) (w : 1+q=k+s*v) :
    let E := (1+p) • A - u • X + u • L
    let F := (1+q) • B - v • Y + v • L
    let M := X + p • L
    let N := Y + q • L
    Rise A B Y X E F N M L ∧
    (r*(1+q)) • E + (k*(1+p)) • N = (s*(1+p)) • F + (k*(1+q)) • M := by
  intro E F M N
  have hi : (r*(1+q)) • E + (k*(1+p)) • N = (s*(1+p)) • F + (k*(1+q)) • M := by
    funext i
    have z := congrFun eq i
    simp only [E,F,N,M,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at z ⊢
    rw [show p=k+r*u-1 by linarith, show q=k+s*v-1 by linarith]
    linear_combination (k+r*u)*(k+s*v)*z
  refine ⟨⟨⟨r,s,1,1,hr,hs,zero_lt_one,zero_lt_one,?_⟩,
      ⟨_,_,_,_,mul_pos hr (by positivity),mul_pos hs (by positivity),
       mul_pos hk (by positivity),mul_pos hk (by positivity),hi⟩,?_,?_,?_,?_,?_,?_⟩,hi⟩
  · rw [one_smul,one_smul]
    exact sub_eq_sub_iff_add_eq_add.mp eq
  · refine ⟨k*v,k*u,u,v,by positivity,by positivity,hu,hv,?_⟩
    funext i
    have z := congrFun eq i
    simp only [E,F,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at z ⊢
    rw [t,w]
    linear_combination -u*v*z
  · refine ⟨q*(1+q),v*(1+q),v,q,by positivity,by positivity,hv,hq,?_⟩
    funext i; simp only [F,N,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
  · exact along _ _ _ hq hp
  · refine ⟨u*(1+p),p*(1+p),p,u,by positivity,by positivity,hp,hu,?_⟩
    funext i; simp only [E,M,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
  · rw [show E = _ from rfl,vadd,vsub,vmul,vmul,on₁,on₃,vmul]
    simp only [mul_zero,sub_zero,zero_add,sgn_mul,sgn_pos hu,one_mul]
  · have eqv : vol E F M L = (1+p)*k*vol A B X L := by
      have e₁ : E = ((1+p) • A - u • X) + u • L := rfl
      have e₂ : F = (k • B + v • (r • A - X)) + v • L := by
        unfold F; rw [eq,w]
        funext i; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring
      rw [e₁,e₂,show M = _ from rfl,vpush,swap₁,swap₂ (k • B + v • (r • A - X)),
        swap₃ _ X _ L,vsub,vmul,vmul,on₂,mul_zero,sub_zero]
      have sw (x : H) : vol x X L A = -vol A x X L := by
        rw [swap₃ x X,swap₂ x X,swap₁ x A]; ring
      rw [sw,swap₂ A _ X,swap₃ A X _ L,vadd,vmul,vmul,vsub,vmul,on₁,on₂,mul_zero,
        sub_zero,mul_zero,add_zero,swap₃ A X L B,swap₂ A X B L]
      ring
    rw [eqv,sgn_mul,sgn_pos (by positivity : 0 < (1+p)*k),one_mul]

end
end HexMesh.Cone.Collar
