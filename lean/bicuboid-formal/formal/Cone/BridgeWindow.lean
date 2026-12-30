import Cone.BridgePoles
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

open Filter Equator
namespace JoinData
variable {q : Positions} {o : Space} (t : JoinData q o)

/-- The usable interval along S + kT is specified by strict affine
inequalities only. The actual star point is taken just off this line. -/
structure Window (k : ℝ) : Prop where
  chart : 0 < t.f.aim k 3
  hi : 0 < t.f.g.q+k*(t.f.g.q-1)
  lo : 0 < t.f.g.p+k*t.f.g.p-1
  s0 : sgn (vol (hom (t.x 3)) (hom (t.x 2)) (hom (t.x 0)) (t.f.aim k)) = sense q o 0
  s1 : sgn (vol (hom (t.x 3)) (hom (t.x 2)) (hom (t.x 7)) (t.f.aim k)) = -sense q o 0
  s2 : sgn (vol (hom (t.x 6)) (hom (t.x 5)) (hom (t.x 2)) (t.f.aim k)) = sense q o 0
  s3 : sgn (vol (hom (t.x 6)) (hom (t.x 5)) (hom (t.x 10)) (t.f.aim k)) = -sense q o 0
  s4 : sgn (vol (hom (t.x 4)) (hom (t.x 0)) (hom (t.x 5)) (t.f.aim k)) = sense q o 0
  s6 : sgn (vol (hom (t.x 9)) (hom (t.x 8)) (hom (t.x 5)) (t.f.aim k)) = sense q o 0
  s7 : sgn (vol (hom (t.x 9)) (hom (t.x 8)) (hom (t.x 10)) (t.f.aim k)) = -sense q o 0
  s8 : sgn (vol (hom (t.x 11)) (hom (t.x 7)) (hom (t.x 10)) (t.f.aim k)) = -sense q o 0

theorem near {k : ℝ} (h : t.Window k) (nz : sense q o 0 ≠ 0) :
    ∀ᶠ e in tiny, Sight t.x (sense q o 0) (dropH (t.f.point k e)) := by
  have nn := neg_ne_zero.mpr nz
  have sky := t.f.sky h.hi
  have ground := t.f.ground h.lo
  rw [t.orient_det,_root_.neg_neg] at sky
  rw [t.orient_det] at ground
  filter_upwards [small_pos,small_linear h.chart (t.f.step 3),
    t.f.steady nz h.s0,
    t.f.steady nn h.s1,
    t.f.steady nz h.s2,
    t.f.steady nn h.s3,
    t.f.steady nz h.s4,
    t.f.steady nz h.s6,
    t.f.steady nn h.s7,
    t.f.steady nn h.s8,
    t.f.steady nz sky,t.f.steady nn ground] with e he pos s0 s1 s2 s3 s4 s6 s7 s8 s10 s11
  have r : Rep (t.f.point k e) (dropH (t.f.point k e)) := ⟨pos,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sign_rep (Rep.unit (t.x 3)) (Rep.unit (t.x 2)) (Rep.unit (t.x 0)) r]
    exact s0
  · rw [sign_rep (Rep.unit (t.x 3)) (Rep.unit (t.x 2)) (Rep.unit (t.x 7)) r]
    exact s1
  · rw [sign_rep (Rep.unit (t.x 6)) (Rep.unit (t.x 5)) (Rep.unit (t.x 2)) r]
    exact s2
  · rw [sign_rep (Rep.unit (t.x 6)) (Rep.unit (t.x 5)) (Rep.unit (t.x 10)) r]
    exact s3
  · rw [sign_rep (Rep.unit (t.x 4)) (Rep.unit (t.x 0)) (Rep.unit (t.x 5)) r]
    exact s4
  · rw [sign_rep t.loc.wx t.loc.dx t.loc.rx r,t.f.west_det,sgn_mul,sgn_pos he,one_mul,t.orient_det]
  · rw [sign_rep (Rep.unit (t.x 9)) (Rep.unit (t.x 8)) (Rep.unit (t.x 5)) r]
    exact s6
  · rw [sign_rep (Rep.unit (t.x 9)) (Rep.unit (t.x 8)) (Rep.unit (t.x 10)) r]
    exact s7
  · rw [sign_rep (Rep.unit (t.x 11)) (Rep.unit (t.x 7)) (Rep.unit (t.x 10)) r]
    exact s8
  · rw [sign_rep t.loc.ix t.loc.xx t.loc.ux r,t.f.east_det,
      sgn_mul,sgn_mul,sgn_minus,sgn_pos he,sgn_pos t.f.g.hp,t.orient_det]
    simp
  · rw [sign_rep t.loc.vx t.loc.ux t.loc.dx r]
    exact s10
  · rw [sign_rep t.loc.vx t.loc.ux t.loc.rx r]
    exact s11

theorem build {k : ℝ} (h : t.Window k) (ad : Admissible q o) :
    Nonempty (ReadyFold q o true) := by
  obtain ⟨e,he⟩ := (t.near h (ad.2.1 0)).exists
  exact t.obtain_fold ad he
end JoinData

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.JoinData.build
