import Cone.FlexRing
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800

def Quad (v : Chain) := Diag (v 0) (v 1) (v 2) (v 3)

lemma near {f : ℝ → ℝ} (h : Continuous f) (x : 0 < f 0) : ∀ᶠ e in tiny, 0 < f e := by
  have b : ∀ᶠ e in 𝓝 (0:ℝ), 0 < f e := h.continuousAt.eventually (lt_mem_nhds x)
  exact b.filter_mono nhdsWithin_le_nhds

private lemma deform {a b c d x y z w : H} {α β γ δ s t u : ℝ}
    (q : α • a + γ • c = β • b + δ • d) (h : α+γ=β+δ)
    (i : ScaleEdge a b x y s) (j : ScaleEdge b c y z t) (k : ScaleEdge d a w x u) :
    (u*(s*γ+t*(β-γ))+s*t*δ-s*u*γ) • x + (s*u*γ) • z =
      (u*(s*γ+t*(β-γ))) • y + (s*t*δ) • w := by
  unfold ScaleEdge at i j k
  funext r
  have g := congrFun q r
  have p := congrFun i r
  have v := congrFun j r
  have f := congrFun k r
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at g p v f ⊢
  linear_combination s*u*t*g - s*u*t*(a r)*h + s*u*γ*v - u*t*(β-γ)*p + s*t*δ*f

lemma draft_quad {w a : Chain} {l : FormH} {s : Index → ℝ}
    (q : Quad w) (lv : ∀ i, l (w i) = 1) (r : Coherent w a s) (L : H) :
    ∀ᶠ e in tiny, Quad (draft w a L e) := by
  obtain ⟨α,β,γ,δ,hα,hβ,hγ,hδ,d⟩ := q
  have h := congrArg l d
  simp only [map_add,map_smul,smul_eq_mul,lv,mul_one] at h
  let b (e : ℝ) := (1-e*s 3)*((1-e*s 0)*γ+(1-e*s 1)*(β-γ))
  let c (e : ℝ) := (1-e*s 0)*(1-e*s 3)*γ
  let f (e : ℝ) := (1-e*s 0)*(1-e*s 1)*δ
  have hb : ∀ᶠ e in tiny, 0 < b e := near (by unfold b;fun_prop) (by simp [b,hβ])
  have hc : ∀ᶠ e in tiny, 0 < c e := near (by unfold c;fun_prop) (by simp [c,hγ])
  have hf : ∀ᶠ e in tiny, 0 < f e := near (by unfold f;fun_prop) (by simp [f,hδ])
  have ha : ∀ᶠ e in tiny, 0 < b e + f e - c e := by
    apply near
    · unfold b f c;fun_prop
    · simp [b,c,f]; linarith
  filter_upwards [ha,hb,hc,hf] with e p v u g
  exact ⟨_,_,_,_,p,v,u,g,deform d h (advance (r 0) L e) (advance (r 1) L e)
    (advance (r 3) L e)⟩

lemma lift_clean {a b c d : H} {w : FormH} (qa : w a=1) (qb : w b=1)
    (qc : w c=1) (qd : w d=1) (s : Diag a b c d) (L : H) :
    Diag (a+L) (b+L) (c+L) (d+L) := by
  simpa only [pushing,qa,qb,qc,qd,one_smul] using s.map (push w L)

lemma near_length (s : Index → ℝ) : ∀ᶠ e in tiny, ∀ i, 0 < 1-e*s i := by
  apply eventually_all.mpr
  intro i
  apply near <;> first | fun_prop | norm_num

lemma near_hom {v : Chain} (a : Chain) (L : H)
    (p : ∀ i, 0 < v i 3) (l : 0 < L 3) : ∀ᶠ e in tiny, ∀ i, 0 < draft v a L e i 3 := by
  apply eventually_all.mpr
  intro i
  simp only [draft,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply near
  · fun_prop
  · simpa using add_pos (p i) l
end
end HexMesh.Cone.Collar.Redraw
