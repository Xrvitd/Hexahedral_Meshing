import Cone.TriSigns

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

/- The W–R interface. Variables are multiplied by m (x+e)
and by x+y on the two sides respectively. -/
def west (e w : ℝ) := tri
  (p.τ e*p.m.val*(e+1)+(p.j e*p.m.val-w)*(p.x-1))
  (p.m.val*(p.j e-p.τ e)-w)
  (p.τ e*p.m.val*(p.y-e)-p.j e*p.m.val*(p.x+p.y)+w*(p.m.val*(p.x+e)+p.x+p.y))

def rear (e w : ℝ) := tri (p.τ e*(p.y+1)+(p.x-1)*w) (w-p.τ e)
  (p.m.val*(p.j e*(p.x+p.y)-p.τ e*(p.y-e))-w*(p.m.val*(p.x+e)+p.x+p.y))
def x9 (e : ℝ) := p.west e p.s
def y9 (e : ℝ) := p.west e 0
def xr (e : ℝ) := p.rear e 0
def yr (e : ℝ) := p.rear e p.s
def sr := tri (p.h/p.T) (p.h/p.T) 0

lemma nnr : Nonneg p.sr := by
  have q := div_pos p.ph p.pT
  simp [Nonneg,sr,tri,Rate.c,q.le]

lemma west0 : inside (p.x9 0) uncut ∧ Across (p.x9 0) (p.y9 0) := by
  have m := p.pm
  have s := p.ps
  have x := p.px
  have y := p.py
  have T := p.pT
  have m' : 0 < p.m.val-p.s := by linarith only [p.reach,mul_pos m T]
  have a := sub_pos.mpr p.x1
  have a1 : 0 < p.m.val*p.x*p.s-p.m.val*(1+p.y) := by
    linarith only [congrArg (fun z => p.m.val*z) p.by_x,mul_pos m s]
  simp only [inside,Across,x9,y9,west,j,τ,uncut,tri,mul_zero,zero_mul,add_zero,
    zero_add,sub_zero,mul_one,one_mul,true_implies]
  refine ⟨⟨?_,?_,p.reach⟩,?_,?_,?_⟩
  · linarith only [a1,mul_pos (add_pos s (mul_pos T m)) (add_pos y zero_lt_one)]
  · linarith only [mul_pos x m']
  · linarith only [mul_pos s (add_pos (add_pos (mul_pos m x) x) y)]
  · linarith only [mul_pos (mul_pos (mul_pos s m) x) (add_pos
      (mul_pos T (add_pos (add_pos m y) zero_lt_one)) (mul_pos m a))]
  · linarith only [mul_pos (mul_pos (mul_pos s m) x) p.cap]

lemma rear0 : OK (p.xr 0) (p.yr 0) p.sr skip3 (p.x+p.y) := by
  have m := p.pm
  have s := p.ps
  have x := p.px
  have y := p.py
  have T := p.pT
  have t1 : 0 < 1-p.T := by linarith only [p.half]
  have a := add_pos x y
  have b : 0 < 1-p.h/p.T*p.s := by linarith only [p.slack,s]
  have g := div_pos p.ph p.pT
  simp only [OK,Post,dx,inside,xr,yr,rear,sr,τ,j,tri,skip3,mul_zero,zero_mul,add_zero,
    sub_zero,zero_sub,one_mul,Bool.true_eq_false,
    true_implies,false_implies,and_true]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · linarith only [mul_pos T (add_pos y zero_lt_one),mul_pos m (add_pos x (mul_pos y t1))]
  · linarith only [mul_pos T y]
  · linarith only [mul_pos x b,y]
  · linarith only [mul_pos a (add_pos (mul_pos (mul_pos m x) p.slack)
      p.westGap)]
  · linarith only [mul_pos a (add_pos (mul_pos T y) (mul_pos s x))]
  · linarith only [mul_pos a p.shift]

lemma westSigns : ∀ᶠ e in tiny, inside (p.x9 e) uncut ∧
    Across (p.x9 e) (p.y9 e) ∧ OK (p.xr e) (p.yr e) p.sr skip3 (p.x+p.y) := by
  obtain ⟨w,_,k⟩ := free (d:=1) zero_lt_one p.west0.1 p.west0.2
  have z : ∀ᶠ e in tiny, OK (p.x9 e) (p.y9 e) w uncut 1 := by
    apply opens k <;> dsimp only [x9,y9,west,j,τ,tri] <;> fun_prop
  refine Eventually.and (z.mono (fun _ t => t.1)) (Eventually.and
    (clears p.west0.2 ?_ ?_ ?_ ?_ ?_ ?_) (opens p.rear0 ?_ ?_ ?_ ?_ ?_ ?_))
  all_goals dsimp only [x9,y9,west,xr,yr,rear,j,τ,tri];fun_prop

end Tune

end
end HexMesh.Cone.Sweep.Trident

