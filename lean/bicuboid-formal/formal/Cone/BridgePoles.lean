import Cone.BridgeVolumes
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

open Filter Equator

lemma sign_rep {a b c d : H} {A B C D : Space}
    (ha : Rep a A) (hb : Rep b B) (hc : Rep c C) (hd : Rep d D) :
    J A B C D = sgn (vol a b c d) := by
  simpa only [J,ha.2,hb.2,hc.2,hd.2] using sig_drop ha.1 hb.1 hc.1 hd.1

private lemma far {V U D A O : H} {a b c : ℝ}
    (eq : V+c • A=a • U+b • D) : vol V U D O = -c*vol A U D O := by
  have h := congrArg (plane U D O) eq
  simp only [map_add,map_smul,smul_eq_mul,p₁,p₂,mul_zero] at h
  change vol U D O V + c * vol U D O A = 0+0 at h
  rw [swap₁,cycle,swap₁ A U,cycle U A]
  linarith only [h]

namespace Beam
variable (f : Beam) {k : ℝ}

lemma sky (h : 0 < f.g.q+k*(f.g.q-1)) :
    sgn (vol f.V f.U f.D (f.aim k)) = -sgn f.det := by
  rw [far f.cap₁,upper_det,sgn_mul,sgn_minus,sgn_pos (mul_pos f.g.ha f.g.hh),
      sgn_mul,sgn_pos h,one_mul,neg_mul,one_mul]

lemma ground (h : 0 < f.g.p+k*f.g.p-1) :
    sgn (vol f.V f.U f.R (f.aim k)) = sgn f.det := by
  rw [far f.cap₂,lower_det,sgn_mul,sgn_minus,sgn_pos (mul_pos f.g.hb f.g.hh),
      sgn_mul,sgn_minus,sgn_pos (mul_pos f.g.hm h)]
  simp

lemma steady {a b c : H} {σ : ℤ} (n : σ ≠ 0)
    (h : sgn (vol a b c (f.aim k)) = σ) :
    ∀ᶠ e in tiny, sgn (vol a b c (f.point k e)) = σ := by
  rcases lt_trichotomy (vol a b c (f.aim k)) 0 with l|z|g
  · filter_upwards [small_linear (neg_pos.mpr l) (-vol a b c f.step)] with e p
    rw [point,vadd,vmul,sgn_neg (by linarith only [p]),←h,sgn_neg l]
  · rw [z,sgn_zero] at h
    exact (n h.symm).elim
  · filter_upwards [small_linear g (vol a b c f.step)] with e p
    rw [point,vadd,vmul,sgn_pos p,←h,sgn_pos g]
end Beam

namespace JoinData
variable {q : Positions} {o : Space} (t : JoinData q o)

lemma orient_det : sgn t.f.det = -sense q o 0 := by
  have h := t.depth
  rw [sign_rep t.loc.ax t.loc.dx t.loc.xx t.loc.ux,t.f.crease_det,sgn_mul,sgn_minus,
      sgn_pos t.f.g.hq,neg_mul,one_mul] at h
  exact neg_eq_iff_eq_neg.mp h

end JoinData

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.steady
