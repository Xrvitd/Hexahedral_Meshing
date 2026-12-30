import Cone.TriRefund

namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Trident Redraw
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH}
open Ratios Adaptive.Double
variable {w : Face → Shape}

/-- The ordinary support planes of the two front faces give both
strict inequalities. There is no extra guide condition on the apex. -/
lemma tridentMargins {r v f : Frame4} {u j d a i t h : ℝ}
    (ra : r.a=v.a) (rb : r.b=v.b)
    (eq : v.d=u • r.a+j • r.b+d • r.d+a • r.o)
    (tr : t • r.b=i • f.d) (hw : h • v.c=i • f.c)
    (pa : 0 < a) (ph : 0 < h)
    (no : 0 < n r.o) (nj : n r.d=0) (nr : 0 < n r.b) (ni : n r.c=0)
    (fa : n f.a=0) (fb : n f.b=0)
    (lo' : 0 < l r.o) (lj : 0 < l r.d) (lr : l r.b=0) (li : l r.c=0) (lw : l v.c=0) :
    0 < 1-d-u ∧ 0 < t-h*(u+j) := by
  have a1 : n r.a=n r.b := by
    simp only [Frame4.c,map_sub,map_add,nj] at ni
    linarith only [ni]
  have b1 : l r.a=l r.d := by
    simp only [Frame4.c,map_sub,map_add,lr] at li
    linarith only [li]
  have z := congrArg (fun q => n q) hw
  have s := congrArg (fun q => n q) tr
  simp only [Frame4.c,←ra,←rb,eq,map_sub,map_add,map_smul,smul_eq_mul,fa,fb,a1,b1,nj,lr]
    at z s lw
  have p : 0 < (1-d-u)*l r.d := by linarith only [lw,mul_pos pa lo']
  have q : 0 < (t-h*(u+j))*n r.b := by linarith only [s,z,mul_pos (mul_pos ph pa) no]
  exact ⟨pos_of_mul_pos_left p lj.le,pos_of_mul_pos_left q nr.le⟩

lemma tridentInput (v : Vista p o Ω) (low : Same p 6 7)
    (y : LitAt p Ω o x) (ad : Admissible p x) (h : Ordered p x w) (r t : Shell.Id → Scale) :
    ∃ b : Trident.Input, b.m=((leaf w r t 8).params (leaf w r t 9)).m ∧
      Fit b (leaf w r t 6).grid (leaf w r t 7).grid (leaf w r t 8).grid (leaf w r t 9).grid := by
  let a := (leaf w r t 6).grid
  let b := (leaf w r t 7).grid
  let z := (leaf w r t 8).grid
  let f := (leaf w r t 9).grid
  let m := ((leaf w r t 8).params (leaf w r t 9)).m
  have nz (k : Face) : (leaf w r t k).grid.det ≠ 0 := by
    intro e
    have j := Double.spin h r t k
    rw [e,sgn_zero] at j
    exact ad.2.1 k j.symm
  obtain ⟨u,j,d,c,eq⟩ := expand4 (nz 6) b.d
  obtain ⟨α,β,γ,δ,ef⟩ := expand4 (nz 8) f.d
  obtain ⟨a0,a1,a2,a3,ao⟩ := Double.reps h r t 6
  obtain ⟨_,_,b2,b3,_⟩ := Double.reps h r t 7
  obtain ⟨g,g0,g1,g3,go,gz⟩ := light6 v y
  have pc := light_pos eq (a0.zero g0) (a1.zero g1) (a3.zero g3) (ao.pos go) (b3.pos gz)
  obtain ⟨c7,k0,k1,k2,k3,k4⟩ := light7 v y
  have nd := light_neg eq pc (a0.zero k0) (a1.zero k1) (a3.pos k4) (ao.pos k3) (b3.zero k2)
  obtain ⟨e,z0,z1,z2,z3,z4⟩ := light5 v y
  have nj : j < 0 := by
    have ep : e b.d=0 := b3.zero z2
    have q0 : e a.a=0 := a0.zero z0
    have q1 : e a.d=0 := a3.zero z1
    have q2 : 0 < e a.b := a1.pos z4
    have q3 : 0 < e a.o := ao.pos z3
    change b.d = u • a.a + j • a.b + d • a.d + c • a.o at eq
    simp only [eq,map_add,map_smul,smul_eq_mul,q0,q1,mul_zero,zero_add,add_zero] at ep
    by_contra! b
    linarith only [ep,mul_nonneg b q2.le,mul_pos pc q3]
  obtain ⟨za,zb,_,zd,zo⟩ := Double.reps h r t 8
  obtain ⟨fa,fb,fc,fd,_⟩ := Double.reps h r t 9
  obtain ⟨n,f0,f1,f3,fo,fz⟩ := light8 v y
  have pδ := light_pos ef (za.zero f0) (zb.zero f1) (zd.zero f3) (zo.pos fo) (fd.pos fz)
  obtain ⟨l,x0,x1,x2,x3,x4⟩ := light9 v y
  have nγ := light_neg ef pδ (za.zero x0) (zb.zero x1) (zd.pos x4) (zo.pos x3) (fd.zero x2)
  obtain ⟨i,pi,ei⟩ := a2.compare (show Rep f.a (p (face 6).c) from fa)
  obtain ⟨s,ps,es⟩ := fd.compare (show Rep a.b (p (face 9).d) from a1)
  obtain ⟨g,pg,eg⟩ := fc.compare (show Rep b.c (p (face 9).c) from b2)
  have tr : (i*s) • a.b = i • f.d := by rw [es,mul_smul]
  have hw : (i*g) • b.c = i • f.c := by rw [eg,mul_smul]
  obtain ⟨ra,rb,_⟩ := Double.grid_eq h r t 6 7 rfl rfl low
  obtain ⟨gap,room⟩ := tridentMargins ra rb eq tr hw pc (mul_pos pi pg)
    (ao.pos fo) (a3.zero f3) (a1.pos fz) (a2.zero f0) (fa.zero f0) (fb.zero f1)
    (ao.pos x3) (a3.pos x4) (a1.zero x2) (a2.zero x0)
    (show l b.c=0 by
      have hs : l f.c=0 := by rw [Frame4.c,map_sub,map_add,show l f.a=0 from fa.zero x0,
        show l f.b=0 from fb.zero x1,show l f.d=0 from fd.zero x2];ring
      rw [eg,map_smul,smul_eq_mul] at hs
      exact (mul_eq_zero.mp hs).resolve_left pg.ne')
  have ro : a.o=f.o := by simp only [a,f,Sheet.grid,Sheet.axes,leaf,h.apex]
  have vo : b.o=f.o := by simp only [b,f,Sheet.grid,Sheet.axes,leaf,h.apex]
  have az : z.a=f.a := by simp only [z,f,Sheet.grid,Sheet.axes,leaf,h.a];rfl
  have bz : z.b=m.val • f.b :=
    (leaf w r t 8).common (leaf w r t 9) rfl (by simp only [leaf,h.b];rfl)
  have oz : z.o=f.o := by simp only [z,f,Sheet.grid,Sheet.axes,leaf,h.apex]
  refine ⟨⟨m,i,i*s,i*g,u,j,-d,α,β,-γ,pi,mul_pos pi ps,mul_pos pi pg,nj,neg_pos.mpr nd,
    neg_pos.mpr nγ,by linarith only [gap],room⟩,rfl,ra.symm,rb.symm,ro,vo,az,bz,oz,ei,tr,hw,⟨c,?_⟩,⟨δ,?_⟩⟩
  · change b.d = u • a.a + j • a.b + (- -d) • a.d + c • f.o
    rw [_root_.neg_neg,←ro];exact eq
  · change f.d = α • f.a + β • (m.val • f.b) + (- -γ) • z.d + δ • f.o
    rw [_root_.neg_neg,←az,←bz,←oz];exact ef

end
end HexMesh.Cone.Collar.Window

