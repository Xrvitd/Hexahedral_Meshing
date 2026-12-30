import Cone.FoldSix
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

/-- Three positive scalars determine both new columns. The last condition
is the common clearance of the two diagonals opposite the folded edge. -/
structure Law where
  m : ℝ
  u : ℝ
  q : ℝ
  gt : 1 < m
  hu : 0 < u
  hq : 0 < q
  margin : (1-u)*(1-q) < m*u*q

namespace Law
variable (g : Law)
def s := 1+g.u*(g.m-1)
def t := 1+g.q*(g.m-1)
def p := g.m*g.u/g.s
def v := g.q/g.t
def a := 1/g.t
def b := g.s/g.m
def h := g.p + g.q - 1
def k := g.u + g.m*g.v - 1

lemma hm : 0 < g.m := zero_lt_one.trans g.gt
lemma hs : 0 < g.s := add_pos zero_lt_one (mul_pos g.hu (sub_pos.mpr g.gt))
lemma ht : 0 < g.t := add_pos zero_lt_one (mul_pos g.hq (sub_pos.mpr g.gt))
lemma hp : 0 < g.p := div_pos (mul_pos g.hm g.hu) g.hs
lemma hv : 0 < g.v := div_pos g.hq g.ht
lemma ha : 0 < g.a := div_pos zero_lt_one g.ht
lemma hb : 0 < g.b := div_pos g.hs g.hm
lemma hh : 0 < g.h := by
  apply pos_of_mul_pos_left _ g.hs.le
  unfold h p
  rw [sub_mul,add_mul,div_mul_cancel₀ _ g.hs.ne']
  unfold s
  linarith only [g.margin]
lemma hk : 0 < g.k := by
  apply pos_of_mul_pos_left _ g.ht.le
  unfold k v
  rw [sub_mul,add_mul,mul_assoc,div_mul_cancel₀ _ g.ht.ne']
  unfold t
  linarith only [g.margin]
lemma ordered : g.a < g.b := by
  rw [a,b,div_lt_div_iff₀ g.ht g.hm,s,t]
  linarith only [mul_pos (sub_pos.mpr g.gt) (sub_pos.mpr g.margin)]

lemma aq : g.a*g.q=g.v := by
  rw [a,v,div_mul_eq_mul_div,one_mul]
lemma ap : g.a+(g.m-1)*g.v=1 := by
  rw [a,v,←mul_div_assoc,←add_div,mul_comm (g.m-1),← show g.t = 1+g.q*(g.m-1) from rfl,
     div_self g.ht.ne']
lemma bp : g.b*g.p=g.u := by
  rw [b,p]
  have s:=g.hs
  have m:=g.hm
  field_simp
lemma bm : g.b*g.m = 1+g.u*(g.m-1) := div_mul_cancel₀ _ g.hm.ne'
lemma first : g.a*g.h = g.a*g.p+g.m*g.v-1 := by
  unfold h
  linarith only [g.aq,g.ap]
lemma second : g.b*g.h = g.b*g.q+g.k/g.m-g.v := by
  apply mul_right_cancel₀ g.hm.ne'
  unfold h k
  rw [sub_mul,add_mul,div_mul_cancel₀ _ g.hm.ne']
  linarith only [congrArg (· * g.m) g.bp,g.bm]
end Law

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Law.ordered
