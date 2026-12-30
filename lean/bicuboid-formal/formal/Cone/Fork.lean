import Cone.Swatch
namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Equator
lemma Clear.reframe {A B D T O U V W X Z : H} {a b d t o : Space}
    (g : Clear A B D T O) (ax : Rep A a) (bx : Rep B b) (dx : Rep D d)
    (tx : Rep T t) (ox : Rep O o)
    (au : Rep U a) (bv : Rep V b) (dw : Rep W d) (tv : Rep X t) (oz : Rep Z o) :
    Clear U V W X Z := by
  obtain ⟨i,j,l,h,hi,hj,hl,hh,eq⟩ := g
  obtain ⟨u,hu,gu⟩ := ax.compare au
  obtain ⟨v,hv,gv⟩ := bx.compare bv
  obtain ⟨w,hw,gw⟩ := dx.compare dw
  obtain ⟨x,hx,gx⟩ := tv.compare tx
  obtain ⟨z,hz,gz⟩ := ox.compare oz
  refine ⟨x*(i*u),x*(j*v),x*(l*w),x*(h*z),by positivity,by positivity,
    by positivity,by positivity,?_⟩
  rw [gx,eq,gu,gv,gw,gz]
  simp only [smul_add,smul_smul,neg_mul,mul_neg]
end Equator
end
end HexMesh.Cone.Sweep

namespace HexMesh.Cone.Shell
open Sweep Sweep.Equator Sweep.Params Collar Proj Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Adaptive
open Ratios
variable {p : Positions} {o : Space} {q : Face → Shape}

def OpenRay (p : Positions) (o : Space) :=
  Clear (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10)) (hom o)

namespace Double
variable (ad : Admissible p o) (h : Ordered p o q) (r w : Id → Scale)

include h in
lemma spin (i : Face) : sgn (leaf q r w i).grid.det = sense p o i := by
  have s := (leaf q r w i).spin
  simp only [leaf,h.a,h.b,h.d,h.apex] at s
  exact s

include h in
lemma boundary (i : Face) (z : Test) :
    sense p o i * (leaf q r w i).grid.disk (leaf q r w i).dye z = outer p o r w i z := by
  rw [Sheet.disk_grid]
  simp only [Sheet.boundary,leaf,h.a,h.b,h.c,h.d,h.apex,outer,footprint,Adaptive.patch]

include h in
lemma grid_eq (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (s : Same p i j) :
    (leaf q r w i).grid.a=(leaf q r w j).grid.a ∧
    (leaf q r w i).grid.b=(leaf q r w j).grid.b ∧
    (leaf q r w i).grid.o=(leaf q r w j).grid.o := by
  simp only [Sheet.grid,Sheet.axes,leaf,h.a,h.b,h.apex,a,b,(exact_test h i j).mp s,and_self]

include h in
lemma reps (i : Face) :
    Rep (leaf q r w i).grid.a (p (face i).a) ∧
    Rep (leaf q r w i).grid.b (p (face i).b) ∧
    Rep (leaf q r w i).grid.c (p (face i).c) ∧
    Rep (leaf q r w i).grid.d (p (face i).d) ∧
    Rep (leaf q r w i).grid.o o := by
  have x := (r (face i).a).pos
  rw [Sheet.gridC]
  simp only [Sheet.grid,Sheet.axes,leaf,h.a,h.b,h.c,h.d,h.apex]
  exact ⟨(Rep.unit _).copy x,(Rep.unit _).copy (mul_pos x (q i).hb),
    (Rep.unit _).copy (mul_pos x (q i).hc),(Rep.unit _).copy (mul_pos x (q i).hd),Rep.unit _⟩

include ad h in
lemma both (top : Same p 0 1) (g : OpenRay p o) :
    ∃ L, Route (leaf q r w 0).grid (leaf q r w 1).grid L skip1 ∧
      Route (leaf q r w 4).grid (leaf q r w 5).grid L skip2 := by
  obtain ⟨a,b,t⟩ := grid_eq h r w 0 1 rfl rfl top
  have l := reps h r w
  have bd : Rep (leaf q r w 4).grid.d (p (face 0).b) := (l 4).2.2.2.1
  have cc : Rep (leaf q r w 4).grid.c (p (face 0).c) := (l 4).2.2.1
  have ya : Rep (leaf q r w 4).grid.a (p (face 1).c) := (l 4).1
  obtain ⟨β,hb,B⟩ := (l 0).2.1.compare bd
  obtain ⟨γ,hc,C⟩ := (l 0).2.2.1.compare cc
  obtain ⟨δ,hy,Y⟩ := (l 1).2.2.1.compare ya
  have eq : (leaf q r w 4).grid.o=(leaf q r w 0).grid.o := by
    simp only [Sheet.grid,Sheet.axes,leaf,h.apex]
  have sp := spin h r w
  have nz : sgn (leaf q r w 0).grid.det ≠ 0 := by rw [sp];exact ad.2.1 0
  have op : sgn (leaf q r w 1).grid.det = -sgn (leaf q r w 0).grid.det := by
    rw [sp,sp,ad.2.2 1,show winding 1 = -1 by decide,neg_one_mul]
  have aq : sgn (leaf q r w 4).grid.det = sgn (leaf q r w 0).grid.det := by
    rw [sp,sp,ad.2.2 4,show winding 4 = 1 by decide,one_mul]
  apply Equator.common (leaf q r w 0).gridP nz op aq a b t eq hb hc hy B C Y
  exact Clear.reframe g (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _)
    (l 4).1 (l 4).2.1 (l 4).2.2.2.1 (l 5).2.2.2.1 (l 4).2.2.2.2

end Double
end Adaptive
end
end HexMesh.Cone.Shell
