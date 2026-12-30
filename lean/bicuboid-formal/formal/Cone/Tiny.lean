import Cone.Back

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


/-- The off-plane coefficients of the opposite transverse vector.
Only λ and the mismatch m have sign restrictions. -/
structure Params where
  m : ℝ
  a : ℝ
  b : ℝ
  l : ℝ
  d : ℝ
  v : ℝ
  x : ℝ
  hm : 1 < m
  hl : 0 < l
  hv : 0 < v
  small : v ≤ 1/8
  hx : 1/4 < x
  gap : 4*v + 4*x < m
  opposite : 0 < 4*a*v+l-4*v

lemma parameters (m a b l d : ℝ) (hm : 1 < m) (hl : 0 < l) :
    ∃ p : Params, p.m=m ∧ p.a=a ∧ p.b=b ∧ p.l=l ∧ p.d=d := by
  let v := min (min (1/8) ((m-1)/8)) (l/(8*(1+|a|)))
  have h : 0 < v := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have i : v ≤ 1/8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have j : v ≤ (m-1)/8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have z : v*(8*(1+|a|)) ≤ l := (le_div_iff₀ (by positivity : (0:ℝ)<8*(1+|a|))).mp (min_le_right _ _)
  have k : 0 < 4*a*v+l-4*v := by
    linarith only [z,hl,mul_le_mul_of_nonneg_right (neg_abs_le a) h.le]
  let x := (m/4-v+1/4)/2
  exact ⟨⟨m,a,b,l,d,v,x,hm,hl,h,i,by unfold x;linarith,by unfold x;linarith,k⟩,rfl,rfl,rfl,rfl,rfl⟩

abbrev tiny := 𝓝[>] (0:ℝ)
lemma small_pos : ∀ᶠ e in tiny, 0 < e := self_mem_nhdsWithin

lemma leading {f g h : ℝ → ℝ} (a : ℝ) (s : 0 < a)
    (c : Continuous g) (ph : ∀ e, 0 < e → 0 < h e)
    (eq : ∀ e, 0 < e → f e * h e = a + e*g e) :
    ∀ᶠ e in tiny, 0 < f e := by
  have t : Continuous (fun e : ℝ => a + e*g e) := by fun_prop
  have u : ∀ᶠ e in 𝓝 (0:ℝ), 0 < a + e*g e := t.continuousAt.eventually
    (lt_mem_nhds (by simpa using s : 0 < a + (0:ℝ)*g 0))
  filter_upwards [u.filter_mono nhdsWithin_le_nhds,small_pos] with e b p
  exact pos_of_mul_pos_left ((eq e p).symm ▸ b) (ph _ p).le

namespace Params
variable (p : Params)
lemma mp : 0 < p.m := zero_lt_one.trans p.hm
lemma xp : 0 < p.x := lt_trans (by norm_num) p.hx
lemma diff : 0 < p.m-4*p.v-4*p.x := by linarith [p.gap]
lemma u₁ : 0 < 7*p.m-8*p.v-3 := by linarith [p.small,p.hm]
lemma u₂ : 0 < 5*p.m-8*p.v-2 := by linarith [p.small,p.hm]
lemma u₃ : 0 < 4*p.m-4*p.v-1 := by linarith [p.small,p.hm]
lemma u₄ : 0 < 8*p.m*p.x-2*p.m+8*p.v+8*p.x-1 := by
  linarith [mul_lt_mul_of_pos_left p.hx p.mp,p.hx,p.hv]
lemma u₅ : 0 < 4*p.m*p.x-p.m+4*p.v+4*p.x := by
  linarith [mul_lt_mul_of_pos_left p.hx p.mp,p.xp,p.hv]
lemma u₆ : 0 < 4*p.x-1 := by linarith [p.hx]
lemma u₇ : 0 < 16*p.m^2-64*p.m*p.v-64*p.m*p.x+9*p.m-4*p.v-4*p.x := by
  linarith [mul_pos p.mp p.diff,p.gap,p.mp]
lemma u₈ : 0 < 4*p.m^2-16*p.m*p.v-16*p.m*p.x+2*p.m-p.x := by
  linarith [mul_pos p.mp p.diff,p.gap,p.mp,p.hv]
end Params

end
end HexMesh.Cone.Sweep

