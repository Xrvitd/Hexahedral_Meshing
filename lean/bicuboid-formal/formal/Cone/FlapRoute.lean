import Cone.LedgeRoute
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}

open Params Ratios Adaptive.Double
variable {w : Face → Shape}


lemma open_face (a b : Sheet) (ha : a.grid.a=b.grid.a)
    (hb : a.grid.b=(a.params b).m.val • b.grid.b) (ho : a.grid.o=b.grid.o)
    {u v d h : ℝ} (pu : 0 < u) (nd : d < 0) (ph : 0 < h)
    (eq : b.grid.d = u • a.grid.a + v • a.grid.b + d • a.grid.d + h • a.grid.o)
    {i j : ℝ} (pi : 0 < i) (pj : 0 < j) :
    ∃ e : ℝ, 0 < e ∧ Route a.grid (a.front b e)
        (i • a.grid.a + j • a.grid.d + a.grid.o) skip3 := by
  let w := (a.params b).m.val
  have pw : 0 < w := (a.params b).m.pos
  let e := 1+|w*v|
  have he : 0 < e := by unfold e;positivity
  have pv : 0 < e+w*v := by unfold e;linarith only [neg_abs_le (w*v)]
  refine ⟨e,he,facing _ _ a.gridP pi pj (add_pos zero_lt_one (mul_pos pw pu)) pv
    (mul_neg_of_pos_of_neg pw nd) (mul_pos pw (add_pos ph zero_lt_one)) ?_⟩
  change b.grid.a + w • (e • b.grid.b + b.grid.d + b.grid.o) = _
  change a.grid.b = w • b.grid.b at hb
  rw [eq,←ha,←ho]
  funext k
  simp only [Frame4.mix,hb,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma front_route (v : Vista p o Ω) (g : Guides p n l m)
    (pm : 0 < m (hom x)) (y : LitAt p Ω o x) (ad : Admissible p x)
    (h : Ordered p x w) (r t : Shell.Id → Scale)
    {c : ℝ} (pc : 0 < c) (sc : c < 1) :
    ∃ e : ℝ, 0 < e ∧ Route (leaf w r t 8).grid ((leaf w r t 8).front (leaf w r t 9) e)
      (c • (leaf w r t 6).grid.c + (1-c) • (leaf w r t 6).grid.d + (leaf w r t 6).grid.o) skip3 := by
  let a := leaf w r t 8
  let b := leaf w r t 9
  have nz : a.grid.det ≠ 0 := by
    intro e
    have j : sgn a.grid.det=sense p x 8 := Double.spin h r t 8
    rw [e,sgn_zero] at j
    exact ad.2.1 8 j.symm
  obtain ⟨i,j,d,z,eq⟩ := expand4 nz b.grid.d
  obtain ⟨a0,a1,_,a3,ao⟩ := Double.reps h r t 8
  obtain ⟨_,_,_,b3,_⟩ := Double.reps h r t 9
  obtain ⟨f,f0,f1,f3,fo,fz⟩ := light8 v y
  have pz := light_pos eq (a0.zero f0) (a1.zero f1) (a3.zero f3) (ao.pos fo) (b3.pos fz)
  obtain ⟨d0,z0,z1,z2,z3,z4⟩ := light9 v y
  have nd := light_neg eq pz (a0.zero z0) (a1.zero z1) (a3.pos z4) (ao.pos z3) (b3.zero z2)
  have pi : 0 < i := by
    have e : m b.grid.d=0 := b3.zero g.mr
    have t0 : m a.grid.a<0 := rep_neg a0 g.mi
    have t1 : m a.grid.b=0 := a1.zero g.mx
    have t2 : m a.grid.d=0 := a3.zero g.mj
    have t3 : 0 < m a.grid.o := ao.pos pm
    simp only [eq,map_add,map_smul,smul_eq_mul,t1,t2,mul_zero,add_zero] at e
    by_contra! u
    linarith only [e,mul_nonneg_of_nonpos_of_nonpos u t0.le,mul_pos pz t3]
  have ha : a.grid.a = b.grid.a := by
    simp only [a,b,Sheet.grid,Sheet.axes,leaf,h.a];rfl
  have hb : a.grid.b = (a.params b).m.val • b.grid.b :=
    a.common b rfl (by simp only [a,b,leaf,h.b];rfl)
  have ho : a.grid.o=b.grid.o := by simp only [a,b,Sheet.grid,Sheet.axes,leaf,h.apex]
  obtain ⟨_,_,ac,ad,_⟩ := Double.reps h r t 6
  obtain ⟨s,ps,ec⟩ := ac.compare (show Rep a.grid.a (p (face 6).c) from a0)
  obtain ⟨u,pu,ed⟩ := ad.compare (show Rep a.grid.d (p (face 6).d) from a3)
  have o6 : (leaf w r t 6).grid.o = a.grid.o := by simp only [a,Sheet.grid,Sheet.axes,leaf,h.apex]
  rw [ec,ed,o6,smul_smul,smul_smul]
  exact open_face a b ha hb ho pi nd pz eq (mul_pos pc ps) (mul_pos (sub_pos.mpr sc) pu)

end
end HexMesh.Cone.Collar.Window
