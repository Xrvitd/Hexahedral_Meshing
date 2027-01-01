import Cone.TriSolid

/-! Numbers for a star of three disks. `a`, `e`, `c` place the common pole,
the tilt grows with `v`. Every condition is linear in `v` with a positive slope. -/
namespace HexMesh.Cone.Sweep.Star
noncomputable section
open Collar Proj Filter Topology Trident
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

structure Knob (m : ℝ) where
  a : ℝ
  e : ℝ
  c : ℝ
  v : ℝ
  a0 : 0 < a
  a1 : a < 1
  e0 : 0 < e
  e1 : e < 1
  c0 : 0 < c
  lo : e*(a+m) < c
  v1 : 1 < v
  h2 : 0 < v+(1-a-c-2*e+a*e)
  h3 : 0 < v+(1-e+m*(1-a)-a)
  h4 : 0 < (a*(e+m)-c)*v-c*(1+2*m)
  h5 : 0 < (1+m)*v+(1+2*m-e*(1+2*m)+a*m*(e-1)-c*m)
  h6 : 0 < m*v+(-a*e+c+m+a*e*m-a*m-c*m-2*e*m)
  h7 : 0 < e*(1+m)*v-c*m

lemma knob {m l g : ℝ} (hm : 0 < m) (hl : 0 < l) (hg : 0 < g) (s t : ℝ) :
    ∃ k : Knob m, l*k.a < g ∧ 0 < t+k.e*s+l*k.v := by
  obtain ⟨a,a0,a1,ag⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ l*a < g := by
    refine ⟨min (1/2) (g/(2*l)),lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/2) (g/(2*l))) hl.le
    have e : l*(g/(2*l)) = g/2 := by field_simp
    linarith only [h,e,hg]
  obtain ⟨e,he⟩ : ∃ e : ℝ, e = a/2 := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c = a*(2*a+3*m)/4 := ⟨_,rfl⟩
  have e0 : 0 < e := by rw [he];positivity
  have e1 : e < 1 := by rw [he];linarith only [a1]
  have c0 : 0 < c := by rw [hc];positivity
  have am := mul_pos a0 hm
  have lo : e*(a+m) < c := by rw [he,hc];linarith only [am]
  have hi : 0 < a*(e+m)-c := by rw [he,hc];linarith only [am]
  have m1 : 0 < 1+m := by positivity
  have em : 0 < e*(1+m) := by positivity
  obtain ⟨v,v1,h2,h3,h4,h5,h6,h7,h8⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((high zero_lt_one (1-a-c-2*e+a*e)).and ((high zero_lt_one (1-e+m*(1-a)-a)).and
      ((high hi (-(c*(1+2*m)))).and ((high m1 (1+2*m-e*(1+2*m)+a*m*(e-1)-c*m)).and
        ((high hm (-a*e+c+m+a*e*m-a*m-c*m-2*e*m)).and
          ((high em (-(c*m))).and (high hl (t+e*s))))))))).exists
  exact ⟨⟨a,e,c,v,a0,a1,e0,e1,c0,lo,v1,by linarith only [h2],by linarith only [h3],
    by linarith only [h4],by linarith only [h5],by linarith only [h6],by linarith only [h7]⟩,
    ag,by linarith only [h8]⟩

namespace Knob
variable {m : ℝ} (k : Knob m)
lemma v0 : 0 < k.v := zero_lt_one.trans k.v1
/-- second coordinate of the common pole -/
def y := 1-k.a+k.c/k.v
def L (f : Frame4) := (k.v-k.e) • f.a + k.y • f.b + f.d
end Knob

end
end HexMesh.Cone.Sweep.Star
