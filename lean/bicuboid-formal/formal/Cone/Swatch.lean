import Cone.Crossing
namespace HexMesh.Cone.Shell
open Sweep Sweep.Equator Sweep.Params Collar Proj Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Sheet
variable (p q : Sheet)

def grid : Frame4 := ⟨p.axes.a,p.axes.b,p.axes.d,p.axes.o⟩
def dye : Dye := ⟨.unit,p.k,p.y,p.l⟩

lemma gridC : p.grid.c = (p.ra.val*p.c) • hom p.C := p.Ccorner
lemma shadeC : p.y.val • p.grid.c = p.rc.val • hom p.C := by
  rw [p.gridC,smul_smul]
  change (p.rc.val/p.ac.val*p.ac.val) • hom p.C = _
  rw [div_mul_cancel₀ _ p.ac.pos.ne']

lemma gridP : p.grid.Pos := by
  refine ⟨?_,?_,?_,?_,zero_lt_one⟩
  · change 0 < p.ra.val*1;simpa using p.ra.pos
  · change 0 < p.ra.val*p.b*1;simpa using mul_pos p.ra.pos p.hb
  · rw [gridC];change 0 < p.ra.val*p.c*1;simpa using mul_pos p.ra.pos p.hc
  · change 0 < p.ra.val*p.d*1;simpa using mul_pos p.ra.pos p.hd

lemma disk_grid (z : Test) : p.grid.disk p.dye z = p.boundary z := by
  simp only [Frame4.disk,dye,p.shadeC,Scale.unit,one_smul]
  change z.face p.axes.a p.axes.b p.axes.c p.axes.d +
    z.tri _ (p.k.val • p.axes.b) p.axes.o -
    z.tri _ (p.l.val • p.axes.d) p.axes.o +
    z.tri p.axes.a (p.l.val • p.axes.d) p.axes.o = _
  rw [p.face,p.right,p.left]
  rfl

lemma common_dye (a : p.ra=q.ra) (b : p.wb=q.wb) (same : p.b=q.b)
    (hr : q.rc.val=p.rc.val*(q.c/p.c)) (hw : q.wd.val=p.wd.val*(q.d/p.d)) :
    p.dye = q.dye := by
  have sk : p.k=q.k := by simp only [k,ab,Shape.bs,a,b,same]
  have sl : p.l=q.l := by
    have v : p.l.val=q.l.val := by
      change p.wd.val / (p.ra.val*p.d) = q.wd.val / (q.ra.val*q.d)
      rw [a,hw]
      have t := q.ra.pos
      have u := p.hd
      have v := q.hd
      field_simp
    exact (show ∀ x y : Scale, x.val=y.val → x=y from by rintro ⟨x,_⟩ ⟨y,_⟩ h;cases h;rfl) _ _ v
  have sy : p.y=q.y := by
    have v : p.y.val=q.y.val := by
      change p.rc.val / (p.ra.val*p.c) = q.rc.val / (q.ra.val*q.c)
      rw [a,hr]
      have t := q.ra.pos
      have u := p.hc
      have v := q.hc
      field_simp
    exact (show ∀ x y : Scale, x.val=y.val → x=y from by rintro ⟨x,_⟩ ⟨y,_⟩ h;cases h;rfl) _ _ v
  rw [dye,dye,sl,sy,sk]

def beamrail (L : H) (e : ℝ) (X : H) : Rail := (X,X+(e*X 3) • L)
lemma beamrail_scale (L : H) (e t : ℝ) (X : H) :
    t • beamrail L e X = beamrail L e (t • X) := by
  apply Prod.ext
  · rfl
  · change t • (X+(e*X 3) • L) = t • X+(e*(t • X) 3) • L
    rw [smul_add,smul_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def debit (L : H) (e : ℝ) (k : Sweep.Cut) (z : Test) :=
  p.grid.holes (p.grid.move L (short p.grid e)) p.dye k z

lemma debit_first (L : H) (e : ℝ) (z : Test) :
    p.debit L e skip1 z = tube z (beamrail L e (p.rc.val • hom p.C))
     (beamrail L e (p.wb.val • hom p.B)) (beamrail L e (hom p.O)) := by
  simp only [debit,Frame4.holes,skip1,Bool.false_eq_true,if_true,if_false,sub_zero,add_zero,
    Frame4.move_c,short_c]
  change tube z (p.y.val • beamrail L e p.grid.c) (p.k.val • beamrail L e p.axes.b)
    (beamrail L e (hom p.O)) = _
  rw [beamrail_scale,beamrail_scale,p.shadeC,p.right]

lemma debit_second (L : H) (e : ℝ) (z : Test) :
    p.debit L e skip2 z = -tube z (beamrail L e (p.rc.val • hom p.C))
     (beamrail L e (p.wd.val • hom p.D)) (beamrail L e (hom p.O)) := by
  simp only [debit,Frame4.holes,skip2,Bool.false_eq_true,if_true,if_false,zero_sub,add_zero,
    Frame4.move_c,short_c]
  change -tube z (p.y.val • beamrail L e p.grid.c) (p.l.val • beamrail L e p.axes.d)
    (beamrail L e (hom p.O)) = _
  rw [beamrail_scale,beamrail_scale,p.shadeC,p.left]
end Sheet
end
end HexMesh.Cone.Shell
