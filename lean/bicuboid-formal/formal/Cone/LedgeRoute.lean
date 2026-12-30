import Cone.LedgeLight
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}

open Params Ratios Adaptive.Double
variable {w : Face → Shape}


lemma ledge_gap {a b : Frame4} {u v d h : ℝ}
    (eq : b.d = u • a.a + v • a.b + d • a.d + h • a.o) (ph : 0 < h)
    (w : n b.d = 0) (k : n a.a < 0) (i : n a.c=0) (j : n a.d=0) (pt : 0 < n a.o) :
    0 < u+v := by
  simp only [Frame4.c,map_sub,map_add,j] at i
  have e : n a.b = n a.a := by linarith
  simp only [eq,map_add,map_smul,smul_eq_mul,e,j,mul_zero,add_zero,←add_mul] at w
  by_contra! t
  linarith only [w,mul_nonneg_of_nonpos_of_nonpos t k.le,mul_pos ph pt]

lemma ledge_room {a b : Frame4} {u v d h : ℝ} (fa : a.a=b.a) (fb : a.b=b.b)
    (eq : b.d = u • a.a + v • a.b + d • a.d + h • a.o) (ph : 0 < h)
    (w : l b.c = 0) (k : l a.a = 0) (i : l a.c=0) (j : 0 < l a.d) (pt : 0 < l a.o) :
    0 < 1-d+v := by
  simp only [Frame4.c,map_sub,map_add,k] at i
  have e : l a.b = -l a.d := by linarith
  simp only [Frame4.c,←fa,←fb,eq,map_sub,map_add,map_smul,smul_eq_mul,k,e,mul_zero] at w
  have z : 0 < (1-d+v) * l a.d := by linarith only [w,mul_pos ph pt]
  exact pos_of_mul_pos_left z j.le

lemma lower_route (v : Vista p o Ω) (low : Same p 6 7)
    (g : Guides p n l m) (pn : 0 < n (hom x)) (pl : 0 < l (hom x))
    (y : LitAt p Ω o x) (ad : Admissible p x) (h : Ordered p x w) (r t : Shell.Id → Scale) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ Route (leaf w r t 6).grid (leaf w r t 7).grid
      (d • (leaf w r t 6).grid.c + (1-d) • (leaf w r t 6).grid.d + (leaf w r t 6).grid.o) skip2 := by
  let a := (leaf w r t 6).grid
  let b := (leaf w r t 7).grid
  have nz : a.det ≠ 0 := by
    intro e
    have j : sgn a.det=sense p x 6 := Double.spin h r t 6
    rw [e,sgn_zero] at j
    exact ad.2.1 6 j.symm
  obtain ⟨i,j,d,z,eq⟩ := expand4 nz b.d
  obtain ⟨a0,a1,a2,a3,ao⟩ := Double.reps h r t 6
  obtain ⟨_,_,b2,b3,_⟩ := Double.reps h r t 7
  obtain ⟨f,f0,f1,f3,fo,fz⟩ := light6 v y
  have pz := light_pos eq (a0.zero f0) (a1.zero f1) (a3.zero f3) (ao.pos fo) (b3.pos fz)
  obtain ⟨d0,z0,z1,z2,z3,z4⟩ := light7 v y
  have nd := light_neg eq pz (a0.zero z0) (a1.zero z1) (a3.pos z4) (ao.pos z3) (b3.zero z2)
  obtain ⟨e,k0,k1,k2,k3,k4⟩ := light5 v y
  have nj : j < 0 := by
    have h := b3.zero k2
    change e b.d=0 at h
    have z0 : e a.a=0 := a0.zero k0
    have z1 : e a.d=0 := a3.zero k1
    have z2 : 0 < e a.b := a1.pos k4
    have z3 : 0 < e a.o := ao.pos k3
    simp only [eq,map_add,map_smul,smul_eq_mul,z0,z1,mul_zero,zero_add,add_zero] at h
    by_contra! u
    linarith only [h,mul_nonneg u z2.le,mul_pos pz z3]
  have sa := ledge_gap (a:=a) (b:=b) eq pz (b3.zero g.nz) (rep_neg a0 g.nk) (a2.zero g.ni)
    (a3.zero g.nj) (ao.pos pn)
  obtain ⟨ha,hb,_⟩ := Double.grid_eq h r t 6 7 rfl rfl low
  have sb := ledge_room (a:=a) (b:=b) ha hb eq pz (b2.zero g.lw) (a0.zero g.lk)
    (a2.zero g.li) (a3.pos g.lj) (ao.pos pl)
  exact landing a b (leaf w r t 6).gridP nj (by linarith) pz sa sb eq
end
end HexMesh.Cone.Collar.Window
