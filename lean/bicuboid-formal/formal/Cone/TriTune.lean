import Cone.TriSolid

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/- A scalar choice for four simultaneous sweeps. No restriction on
the sign of the mismatch m−1, or on the in-plane coefficients a,b. -/
structure Input where
  m : Scale
  i : ℝ
  t : ℝ
  h : ℝ
  u : ℝ
  v : ℝ
  n : ℝ
  a : ℝ
  b : ℝ
  l : ℝ
  pi : 0 < i
  pt : 0 < t
  ph : 0 < h
  nv : v < 0
  pn : 0 < n
  pl : 0 < l
  gap : 0 < 1+n-u
  room : 0 < t-h*(u+v)

structure Tune extends Input where
  T : ℝ
  pT : 0 < T
  lt : T < t
  lh : T < h
  half : T < 1/4
  short : 4*T < m.val
  left : 0 < n*t-T*(u+v)

lemma tune (p : Input) : ∃ j : Tune, j.toInput = p := by
  have f : ∀ᶠ z in tiny, 0 < p.n*p.t-z*(p.u+p.v) := by
    apply persists (by fun_prop)
    simpa using mul_pos p.pn p.pt
  have eventually_lt_nhdsWithin {a : ℝ} (ha : 0 < a) : ∀ᶠ z in tiny, z < a :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  obtain ⟨T,a,b,c,d,e,g⟩ := (small_pos.and (f.and ((eventually_lt_nhdsWithin p.pt).and
    ((eventually_lt_nhdsWithin p.ph).and
      ((eventually_lt_nhdsWithin (show (0:ℝ)<1/4 by norm_num)).and
       (eventually_lt_nhdsWithin (show 0<p.m.val/4 by have := p.m.pos; positivity))))))).exists
  exact ⟨⟨p,T,a,c,d,e,by linarith only [g],b⟩,rfl⟩

namespace Tune
variable (p : Tune)

def s := p.T/(p.h+1/2)
def y := 1/p.m.val
def x := 1+(1+p.y)/p.s
def r := (p.h-p.T)/(p.x+p.y)
def k₀ := 1+p.y*p.r
def p₀ := (p.k₀+p.r)/p.m.val
def k (e : ℝ) := p.k₀+p.m.val*e
def a₀ (e : ℝ) := p.p₀+e
def τ (e : ℝ) := p.T-(1+p.m.val)*e
def j (e : ℝ) := 1+p.r*e
def step (e : ℝ) := p.a₀ e*(p.m.val*e*p.l)/(1+p.m.val*e*p.l)
def ℓ := 2/p.p₀
lemma pm : 0 < p.m.val := p.m.pos
lemma ps : 0 < p.s := div_pos p.pT (add_pos p.ph (by norm_num))
lemma py : 0 < p.y := one_div_pos.mpr p.pm
lemma x1 : 1 < p.x := lt_add_of_pos_right _ (div_pos (add_pos zero_lt_one p.py) p.ps)
lemma px : 0 < p.x := zero_lt_one.trans p.x1
lemma pr : 0 < p.r := div_pos (sub_pos.mpr p.lh) (add_pos p.px p.py)
lemma pk : 0 < p.k₀ := add_pos zero_lt_one (mul_pos p.py p.pr)
lemma pp : 0 < p.p₀ := div_pos (add_pos p.pk p.pr) p.pm
lemma pl' : 0 < p.ℓ := div_pos (by norm_num) p.pp

lemma reach : 0 < p.m.val*(1-p.T)-p.s := by
  have h : p.s < 2*p.T := by
    exact (div_lt_iff₀ (by have := p.ph; positivity : 0 < p.h+1/2)).mpr
      (by linarith only [mul_pos p.pT p.ph])
  linarith only [h,p.short,p.pm,mul_lt_mul_of_pos_left p.half p.pm]

lemma cap : 0 < p.m.val-(1+p.m.val)*p.T := by
  linarith only [p.reach,p.short,mul_lt_mul_of_pos_left p.half p.pm,p.pm]

lemma slack : 0 < 1-p.h/p.T*p.s-p.s := by
  have t := p.pT
  have h := p.ph
  unfold s
  field_simp
  linarith only [p.half]

lemma shift : 0 < p.s-p.T+p.h/p.T*p.s*p.T := by
  have t := p.pT
  have h := p.ph
  unfold s
  field_simp
  linarith only [p.pT]

lemma by_x : p.s*p.x=p.s+1+p.y := by
  unfold x
  have a:=p.ps
  field_simp
  ring
lemma by_y : p.m.val*p.y=1 := by
  unfold y
  have a:=p.pm
  field_simp

lemma westGap :
    0 < (p.y+1)*p.T*(1-p.h/p.T*p.s)+p.m.val*p.y*(1-p.T)-p.s*(p.y+1) := by
  have t := p.pT
  have h := p.ph
  have m := p.pm
  have e : p.T*(1-p.h/p.T*p.s) = p.s/2 := by
    unfold s;field_simp;ring
  have w : p.s < 2*p.T := (div_lt_iff₀ (by positivity : 0<p.h+1/2)).mpr
    (by linarith only [mul_pos t h])
  have j : p.s*p.y < 1/2 := by
    unfold y
    rw [← div_eq_mul_one_div]
    exact (div_lt_iff₀ m).mpr (by linarith only [w,p.short])
  rw [p.by_y,mul_assoc (p.y+1),e]
  linarith only [w,j,p.half]

lemma by_r : p.r*(p.x+p.y)=p.h-p.T :=
  div_mul_cancel₀ _ (add_pos p.px p.py).ne'
lemma by_p : p.m.val*p.p₀=p.k₀+p.r :=
  mul_div_cancel₀ _ p.pm.ne'
lemma by_l : p.ℓ*p.p₀=2 := div_mul_cancel₀ _ p.pp.ne'
end Tune

end
end HexMesh.Cone.Sweep.Trident

