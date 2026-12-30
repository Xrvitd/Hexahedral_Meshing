import Cone.TriSigns

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

namespace Tune
variable (p : Tune)

/- Pair 6/7. Coordinates are scaled by i on the first side, i n
on the second. Thus no division by a varying transverse coefficient
enters the signs. -/
def x6 (e : ℝ) := tri (p.τ e-p.h*p.u) (p.t*p.j e-p.τ e-p.h*p.v) (p.h*(1+p.n)-p.τ e)
def y6 (e : ℝ) := tri (p.τ e) (p.t*p.j e-p.τ e) (-p.τ e)
def s6 := tri (p.i/p.t) (p.i/p.t) (2*p.i/p.T)
def x7 (e : ℝ) := tri (p.τ e*(p.n-p.u)) ((p.t*p.j e-p.τ e)*p.n-p.τ e*p.v) (p.τ e)
def y7 (e : ℝ) := tri (p.n*p.τ e+(p.h-p.τ e)*p.u)
    ((p.t*p.j e-p.τ e)*p.n+(p.h-p.τ e)*p.v) (p.τ e-p.h*(1+p.n))
def s7 := tri 0 0 (p.i/p.T)

lemma nn6 : Nonneg p.s6 := by
  have h := div_pos p.pi p.pt
  have b := div_pos (mul_pos (show 0<(2:ℝ) by norm_num) p.pi) p.pT
  simp only [Nonneg,s6,tri,Rate.c]
  exact ⟨h.le,h.le,by linarith,b.le,trivial⟩

lemma nn7 : Nonneg p.s7 := by
  have t := div_pos p.pi p.pT
  simp [Nonneg,s7,tri,Rate.c,t.le]

lemma zero6 : OK (p.x6 0) (p.y6 0) p.s6 skip1 p.i ∧ Across (p.x6 0) (p.y6 0) := by
  have t := p.pt
  have T := p.pT
  have i := p.pi
  have h := p.ph
  have n := p.pn
  have nv := p.nv
  have lt := sub_pos.mpr p.lt
  have xy : dx p.s6 (p.y6 0) = -p.i := by
    simp only [dx,s6,y6,j,τ,tri,mul_zero,add_zero,sub_zero,mul_one]
    field_simp
    ring
  have pos : 0 < dx p.s6 (p.x6 0) := by
    have a : 0 < p.h*(1+p.n)-p.T := by linarith only [p.lh,mul_pos h n]
    have b := add_pos (mul_pos (div_pos i t) p.room)
      (mul_pos (div_pos (mul_pos (show 0<(2:ℝ) by norm_num) i) T) a)
    simp only [dx,s6,x6,j,τ,tri,mul_zero,add_zero,sub_zero,mul_one]
    linarith only [b]
  have one := mul_pos h p.gap
  have z := add_pos i pos
  have b : 0 < p.t-p.T-p.h*p.v := sub_pos.mpr ((mul_neg_of_pos_of_neg h nv).trans lt)
  simp only [OK,Post,inside,Across,x6,y6,τ,j,tri,skip1,mul_zero,sub_zero,
    add_zero,mul_one,Bool.true_eq_false,true_implies,false_implies,true_and,add_neg_cancel] at pos xy z ⊢
  rw [xy]
  refine ⟨⟨⟨?_,b⟩,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · linarith only [p.room]
  · linarith only [i,pos]
  · linarith only [mul_pos i one]
  · linarith only [mul_pos z t,mul_pos i p.room]
  · linarith only [mul_pos z lt,mul_pos i b]
  · linarith only [h,mul_pos h n]
  · linarith only [mul_pos one T]
  · linarith only [mul_pos (mul_pos h (add_pos zero_lt_one n)) lt,
      mul_pos (mul_pos h T) (neg_pos.mpr nv)]

lemma zero7 : OK (p.x7 0) (p.y7 0) p.s7 skip1 (p.n*p.i) := by
  have T := p.pT
  have n := p.pn
  have i := p.pi
  have h := p.ph
  have b : 0 < (p.t-p.T)*p.n-p.T*p.v :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg T p.nv).trans (mul_pos (sub_pos.mpr p.lt) n))
  have one := p.gap
  simp only [OK,Post,inside,dx,x7,y7,s7,τ,j,tri,skip1,mul_zero,sub_zero,
    zero_mul,zero_add,add_zero,mul_one,Bool.true_eq_false,true_implies,false_implies,true_and]
  refine ⟨⟨?_,b⟩,?_,?_,?_,?_⟩
  · linarith only [p.left]
  · convert add_pos (mul_pos n i) (mul_pos (div_pos i T) (mul_pos h (add_pos zero_lt_one n))) using 1
    ring
  · convert mul_pos (mul_pos i T) (mul_pos n one) using 1
    field_simp
    ring
  · convert mul_pos i (add_pos (mul_pos n p.left)
      (mul_pos (div_pos h T) (mul_pos (add_pos zero_lt_one n) (mul_pos n p.pt)))) using 1
    field_simp
    ring
  · convert mul_pos i (add_pos (mul_pos n b)
      (mul_pos (div_pos h T) (mul_pos (add_pos zero_lt_one n) (mul_pos n (sub_pos.mpr p.lt))))) using 1
    field_simp
    ring

lemma bottom : ∀ᶠ e in tiny,
    (OK (p.x6 e) (p.y6 e) p.s6 skip1 p.i ∧ Across (p.x6 e) (p.y6 e)) ∧
    OK (p.x7 e) (p.y7 e) p.s7 skip1 (p.n*p.i) := by
  refine Eventually.and (Eventually.and (opens p.zero6.1 ?_ ?_ ?_ ?_ ?_ ?_)
    (clears p.zero6.2 ?_ ?_ ?_ ?_ ?_ ?_)) (opens p.zero7 ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals dsimp only [x6,x7,y6,y7,tri,τ,j];fun_prop

end Tune

end
end HexMesh.Cone.Sweep.Trident

