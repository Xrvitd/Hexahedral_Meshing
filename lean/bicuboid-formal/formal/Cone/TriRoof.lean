import Cone.TriFront

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

/- For the roof F–E, the critical signed minors vanish only in the
limit. Removing the linear factor produces the strict margins. -/
def dG (e : ℝ) := p.m.val*(p.x+e)+p.y+1
def big := p.m.val*(p.x+p.y)+p.y+1
def xG (e : ℝ) := tri
    (e^2*(-p.m.val^2-p.m.val)+e*(-p.m.val^2*p.x+p.m.val*p.p₀-p.m.val)-p.m.val*p.p₀*p.y)
    (e^2*(p.m.val^2+p.m.val)+e*(p.m.val^2*p.x+p.m.val+p.y+1)+p.m.val*p.p₀*(p.x+p.y))
    (e^2*p.m.val^2+e*(p.m.val^2*p.x+p.m.val)+p.m.val*p.p₀*p.y)
def yG (e : ℝ) := tri ((p.xG e).a+p.k e*p.big) ((p.xG e).b-p.k e*p.m.val*(p.x+p.y))
  ((p.xG e).d-p.k e*(e*p.m.val+p.big))
def sG := tri 0 (p.m.val*p.ℓ) p.ℓ

lemma nnG : Nonneg p.sG := by
  have a := mul_pos p.pm p.pl'
  simp [Nonneg,sG,tri,Rate.c,a.le,p.pl'.le,(add_pos a p.pl').le]
lemma pdG : 0 < p.dG 0 := by
  unfold dG
  have := p.px;have := p.py;have := p.pm;positivity
lemma big_pos : 0 < p.big := by
  unfold big
  have := p.px;have := p.py;have := p.pm;positivity

lemma atG : keep (p.xG 0) (p.yG 0) p.sG (p.dG 0) := by
  have m := p.pm
  have x := p.px
  have y := p.py
  have u := p.pp
  have k1 := p.pk
  have w := p.pl'
  have z := p.pdG
  have b : 0 < p.ℓ*p.k₀*p.p₀-p.k₀+p.p₀ := by
    linarith only [congrArg (fun v => p.k₀*v) p.by_l,u,k1]
  simp only [keep,dx,xG,yG,sG,k,tri,big,zero_mul,add_zero,zero_add,mul_zero]
  refine ⟨?_,?_,?_⟩
  · have B := p.big_pos
    unfold big at B
    linarith only [z,mul_pos (mul_pos w k1) B,
      mul_pos (mul_pos (mul_pos w k1) (pow_pos m 2)) (add_pos x y)]
  · have g : 0 < p.ℓ*p.k₀*(p.m.val^2+p.m.val)*p.p₀*(p.x+p.y)+p.k₀*(p.y+1)+p.m.val*p.p₀*p.x :=
      by positivity
    unfold dG at *
    linarith only [mul_pos z g]
  · unfold dG at *
    linarith only [mul_pos (mul_pos (mul_pos m (add_pos x y)) z) b]

lemma crossG : ∀ᶠ e in tiny, Across (p.xG e) (p.yG e) := by
  have a : ∀ᶠ e in tiny, 0 < (p.xG e).d-(p.yG e).d := by
    apply persists (by dsimp only [xG,yG,tri,k];fun_prop)
    simp only [xG,yG,k,tri]
    linarith only [mul_pos p.pk p.big_pos]
  have c : ∀ᶠ e in tiny, 0 < (p.xG e).d*(p.yG e).b-(p.xG e).b*(p.yG e).d := by
    apply persists (by dsimp only [xG,yG,tri,k];fun_prop)
    have g := mul_pos (mul_pos (mul_pos (mul_pos p.pk p.pm) p.pp)
      (add_pos p.px p.py)) p.pdG
    simp only [xG,yG,k,tri,big]
    unfold dG at g
    linarith only [g]
  have b : ∀ᶠ e in tiny, 0 < (p.xG e).d*(p.yG e).a-(p.xG e).a*(p.yG e).d := by
    apply slope (g:=fun e => p.k e*p.m.val*(p.p₀-e*(p.m.val+1))*p.dG e)
    · unfold k dG;fun_prop
    · simpa only [k,mul_zero,add_zero,zero_mul,sub_zero] using
        mul_pos (mul_pos (mul_pos p.pk p.pm) p.pp) p.pdG
    intro e
    simp only [xG,yG,tri,big,dG]
    ring
  filter_upwards [a,b,c] with e i j l
  exact ⟨i,j,l⟩

lemma roofSigns : ∀ᶠ e in tiny, OK (p.xG e) (p.yG e) p.sG skip1 (p.dG e) ∧
    Across (p.xG e) (p.yG e) := by
  refine Eventually.and (valid ?_ ?_ ?_ ?_ p.atG ?_) p.crossG
  · unfold smooth;dsimp only [xG,tri];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  · unfold smooth;dsimp only [yG,xG,tri,k];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  · unfold dG;fun_prop
  · have a : ∀ᶠ e in tiny, 0 < (p.xG e).a+(p.xG e).b := by
      apply persists (by dsimp only [xG,tri];fun_prop)
      simp only [xG,tri]
      linarith only [mul_pos (mul_pos p.pm p.pp) p.px]
    have b : ∀ᶠ e in tiny, 0 < (p.xG e).b := by
      apply persists (by dsimp only [xG,tri];fun_prop)
      simp only [xG,tri]
      linarith only [mul_pos (mul_pos p.pm p.pp) (add_pos p.px p.py)]
    filter_upwards [a,b] with e x y
    exact ⟨by simp [skip1],fun _ => x,fun _ => y⟩
  · apply slope (g:=fun e => p.m.val*p.dG e*
        (p.ℓ*p.k e*(p.p₀-e*(p.m.val+1)^2)-e-p.k e+p.p₀))
    · unfold k dG;fun_prop
    · apply mul_pos (mul_pos p.pm p.pdG)
      simp only [k,mul_zero,zero_mul,add_zero,sub_zero]
      linarith only [congrArg (fun v => p.k₀*v) p.by_l,p.pp,p.pk]
    intro e
    simp only [lateral,dx,xG,yG,sG,tri,big,dG]
    ring

end Tune

end
end HexMesh.Cone.Sweep.Trident

