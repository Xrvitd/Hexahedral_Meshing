import Cone.TriRoof

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

def dD := p.m.val*p.y
def yD (e : ℝ) := tri
    (e*(p.m.val^2*p.x+p.m.val)+p.m.val*p.p₀*p.y)
    (e*(-p.m.val^2*p.x+p.m.val*p.y))
    (-e^2*p.m.val^2+e*(-p.m.val^2*p.x-p.m.val)-p.m.val*p.p₀*p.y)
def xD (e : ℝ) := tri ((p.yD e).a-p.k e*p.big)
    ((p.yD e).b+p.k e*p.m.val*(p.x+p.y)) ((p.yD e).d+p.k e*(e*p.m.val+p.big))
def sD := tri 0 (2/p.T-1) 1

lemma nnD : Nonneg p.sD := by
  have g : 0 < 2/p.T-1 := sub_pos.mpr ((one_lt_div p.pT).mpr (by linarith [p.half]))
  simp only [Nonneg,sD,Rate.c,tri]
  exact ⟨le_rfl,g.le,by linarith,zero_le_one,trivial⟩

lemma pdD : 0 < p.dD := mul_pos p.pm p.py

lemma atD : keep (p.xD 0) (p.yD 0) p.sD p.dD := by
  have m := p.pm
  have x := p.px
  have y := p.py
  have T := p.pT
  have u := p.pp
  have k1 := p.pk
  have w := div_pos (show (0:ℝ)<2 by norm_num) T
  simp only [keep,dx,xD,yD,dD,sD,k,tri,big,zero_mul,mul_zero,one_mul,add_zero]
  refine ⟨?_,?_,?_⟩
  · have h : 0 < p.k₀*p.y+p.k₀+p.m.val*p.y+2/p.T*p.k₀*p.m.val*(p.x+p.y) := by positivity
    linarith only [h]
  · have h : 0 < p.m.val^2*p.p₀*p.y*(p.y+2/p.T*p.k₀*(p.x+p.y)) := by positivity
    linarith only [h]
  · have h : 0 < p.k₀*p.m.val^2*p.p₀*p.y*(p.x+p.y) := by positivity
    linarith only [h]

lemma hinge : ∀ᶠ e in tiny, OK (p.xD e) (p.yD e) p.sD skip2 p.dD := by
  apply valid (d:=fun _ => p.dD) _ _ continuous_const _ p.atD
  · apply slope (g:=fun e => p.m.val^2*p.y*
      (-e*p.m.val+p.k e*p.p₀-2/p.T*e*p.k e*(p.m.val+1)))
    · unfold k;fun_prop
    · apply mul_pos (mul_pos (pow_pos p.pm 2) p.py)
      simpa [k] using mul_pos p.pk p.pp
    intro e
    simp only [lateral,dx,xD,yD,sD,tri,big,dD]
    ring
  · unfold smooth;dsimp only [xD,yD,k,tri];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  · unfold smooth;dsimp only [yD,tri];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  · have b : ∀ᶠ e in tiny, 0 < (p.xD e).b := by
      apply persists (by dsimp only [xD,yD,k,tri];fun_prop)
      simp only [xD,yD,k,tri]
      linarith only [mul_pos (mul_pos p.pk p.pm) (add_pos p.px p.py)]
    filter_upwards [b,small_pos] with e h he
    refine ⟨fun _ => ?_,by simp [skip2],fun _ => h⟩
    simp only [xD,yD,k,tri]
    linarith only [mul_pos (mul_pos he p.pm) p.pk]

end Tune

end
end HexMesh.Cone.Sweep.Trident

