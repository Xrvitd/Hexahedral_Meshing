import Cone.BridgeCharts
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

structure Placed (x : ℕ → Space) (f : Beam) : Prop where
  ax : Rep f.A (x 3)
  dx : Rep f.D (x 0)
  wx : Rep f.W (x 4)
  xx : Rep f.X (x 7)
  ix : Rep f.I (x 11)
  rx : Rep f.R (x 8)
  ux : Rep f.U (x 12)
  vx : Rep f.V (x 13)

namespace Placed
variable {x : ℕ → Space} {f : Beam} (r : Placed x f)
include r

lemma top : D (x 13) (x 12) (x 3) (x 0) :=
  descend r.vx r.ux r.ax r.dx
    ⟨1,f.g.a,f.g.a*f.g.h,f.g.k,zero_lt_one,f.g.ha,mul_pos f.g.ha f.g.hh,
      f.g.hk,by rw [one_smul];exact f.cap₁⟩
lemma base : D (x 13) (x 12) (x 11) (x 8) :=
  descend r.vx r.ux r.ix r.rx
    ⟨1,f.g.b,f.g.b*f.g.h,f.g.k/f.g.m,zero_lt_one,f.g.hb,mul_pos f.g.hb f.g.hh,
      div_pos f.g.hk f.g.hm,by rw [one_smul];exact f.cap₂⟩
lemma left : D (x 4) (x 0) (x 13) (x 8) :=
  descend r.wx r.dx r.vx r.rx
    ⟨1,f.g.u,1,f.g.v,zero_lt_one,f.g.hu,zero_lt_one,f.g.hv,by simp only [one_smul];exact f.DA⟩
lemma right : D (x 11) (x 7) (x 3) (x 12) :=
  descend r.ix r.xx r.ax r.ux
    ⟨f.g.q,1,f.g.p,1,f.g.hq,zero_lt_one,f.g.hp,zero_lt_one,
      by simp only [one_smul];rw [f.IX,add_comm]⟩

theorem folds (m : Marking) (b : m.x = x)
    (l : D (x 4) (x 0) (x 3) (x 7))
    (h : D (x 11) (x 7) (x 4) (x 8))
    {σ : ℤ} (s : J (x 3) (x 0) (x 7) (x 12) = σ) : m.bridge σ := by
  subst x
  exact ⟨l.flip.rot.rot,r.base.rot.flip,r.top.rot.rot,r.left.rot.flip,h.flip.rot.rot,r.right.rot,s⟩

theorem direction {o : Space} {σ : ℤ}
    (a : Chart x o σ 13 12 3 0) (b : Chart x o (-σ) 13 12 11 8) : a.b < b.b := by
  have e := a.measure r.vx r.ux r.ax r.dx zero_lt_one
    ((show (1:ℝ) • f.V + (f.g.a*f.g.h) • f.A = _ by rw [one_smul]).trans f.cap₁)
  have h := b.measure r.vx r.ux r.ix r.rx zero_lt_one
    ((show (1:ℝ) • f.V + (f.g.b*f.g.h) • f.I = _ by rw [one_smul]).trans f.cap₂)
  rw [e,h,one_mul]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right f.g.ordered r.ux.1) (inv_pos.mpr r.vx.1)
end Placed

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Placed.direction
