import Cone.BridgeFaces
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

structure Crossed (x : ℕ → Space) (f : Beam) where
  F : FormH
  G : FormH
  rearC : F (hom (x 1)) = 0
  rearZ : F (hom (x 5)) = 0
  rearD : 0 < F (hom (x 0))
  frontY : G (hom (x 6)) = 0
  frontJ : G (hom (x 10)) = 0
  frontX : 0 < G (hom (x 7))
  rise : F f.W = f.g.u * F f.D
  sink : G f.X = f.g.q * G f.I

namespace Crossed
variable {x : ℕ → Space} {f : Beam} {o : Space} {σ : ℤ}
    (t : Crossed x f) (r : Placed x f)
include t r

theorem left (l : Chart x o σ 4 0 1 5) (w : Chart x o (-σ) 4 0 13 8) :
    l.b = w.b := by
  have e := w.measure r.wx r.dx r.vx r.rx (w:=1) (j:=1) (i:=f.g.u) (k:=f.g.v)
    zero_lt_one (by simp only [one_smul];exact f.DA)
  rw [e,l.via_plane t.F t.rearC t.rearZ t.rearD,one_mul]
  have g:=t.rise
  rw [r.wx.eq,r.dx.eq,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
  apply (div_eq_iff t.rearD.ne').mpr
  rw [mul_assoc]
  apply mul_left_cancel₀ r.wx.1.ne'
  rw [←mul_assoc,mul_inv_cancel₀ r.wx.1.ne',one_mul]
  linarith only [g]

theorem right (l : Chart x o (-σ) 11 7 6 10) (w : Chart x o σ 11 7 3 12) :
    l.b = w.b := by
  have e := w.measure r.ix r.xx r.ax r.ux (w:=f.g.q) (i:=1) (j:=f.g.p) (k:=1)
    f.g.hq (by simp only [one_smul];rw [f.IX,add_comm])
  rw [e,l.via_plane t.G t.frontY t.frontJ t.frontX,one_mul]
  have g:=t.sink
  rw [r.xx.eq,r.ix.eq,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
  apply (div_eq_iff t.frontX.ne').mpr
  rw [mul_assoc]
  apply mul_left_cancel₀ (mul_pos f.g.hq r.ix.1).ne'
  rw [←mul_assoc,mul_inv_cancel₀ (mul_pos f.g.hq r.ix.1).ne',one_mul]
  linarith only [g]
end Crossed

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Crossed.right
