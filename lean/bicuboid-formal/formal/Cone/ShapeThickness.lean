import Cone.ShapeBox

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

/- A thin physical slab forces a large inverse unless the other
directions also contract. Coordinates are physical, not parametric. -/
namespace Cols

def low (p : Cols) : Space := ![p.a 2,p.b 2,p.c 2]
lemma zrow (p : Cols) : dot p.low p.co.low=p.volume := by
  simp [low,dot,co,cross,volume,triple]
  ring

lemma low_le (p : Cols) : euclid p.low ≤ p.fro := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨p.fro_nn,?_⟩
  rw [fro_sq]
  simp [pairing,low,dot]
  nlinarith only [sq_nonneg (p.a 0),sq_nonneg (p.a 1),sq_nonneg (p.b 0),
    sq_nonneg (p.b 1),sq_nonneg (p.c 0),sq_nonneg (p.c 1)]

lemma abs_dot (a b : Space) : |dot a b| ≤ euclid a*euclid b := by
  have t : euclid (-a)=euclid a := by simp [euclid]
  have h := inner_le (-a) b
  rw [t] at h
  simp only [Pi.neg_apply] at h
  exact abs_le.mpr ⟨by unfold dot;linarith only [h],inner_le a b⟩

lemma width (p : Cols) {h : ℝ} (hh : 0 < h)
    (a : |p.a 2| ≤ h) (b : |p.b 2| ≤ h) (c : |p.c 2| ≤ h) :
    |p.volume| ≤ (Real.sqrt 3*h)*p.co.fro := by
  have z : euclid p.low ≤ Real.sqrt 3*h := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    change p.a 2 ^ 2 + p.b 2 ^ 2 + p.c 2 ^ 2 ≤ _
    nlinarith only [sq_le_sq.mpr (a.trans (le_abs_self _)),sq_le_sq.mpr (b.trans (le_abs_self _)),
      sq_le_sq.mpr (c.trans (le_abs_self _))]
  rw [←p.zrow]
  exact (abs_dot p.low p.co.low).trans (mul_le_mul z p.co.low_le (euclid_nn _) (by positivity))

lemma components (p : Cols) :
    |p.a 0| ≤ p.fro ∧ |p.b 0| ≤ p.fro ∧ |p.c 0| ≤ p.fro := by
  have g : p.a 0 ^2 + p.b 0 ^2 + p.c 0 ^2 ≤ p.fro^2 := by
    rw [fro_sq]
    unfold pairing dot
    nlinarith only [sq_nonneg (p.a 1),sq_nonneg (p.a 2),sq_nonneg (p.b 1),
      sq_nonneg (p.b 2),sq_nonneg (p.c 1),sq_nonneg (p.c 2)]
  have aux {x : ℝ} (h : x^2 ≤ p.fro^2) : |x| ≤ p.fro := by
    simpa only [abs_of_nonneg p.fro_nn] using sq_le_sq.mp h
  refine ⟨aux ?_,aux ?_,aux ?_⟩ <;> nlinarith [sq_nonneg (p.a 0),sq_nonneg (p.b 0),
    sq_nonneg (p.c 0)]

lemma aspect (p : Cols) {h K : ℝ} (hh : 0 < h)
    (a : |p.a 2| ≤ h) (b : |p.b 2| ≤ h) (c : |p.c 2| ≤ h)
    (nz : p.volume ≠ 0) (q : p.condition ≤ K) : p.fro ≤ 3*K*(Real.sqrt 3*h) := by
  have s := p.width hh a b c
  have t := abs_pos.mpr nz
  have z : 0 < p.co.fro := pos_of_mul_pos_right (t.trans_le s) (by positivity)
  have y := (div_le_iff₀ (by positivity : 0 < 3*|p.volume|)).mp q
  have u : 0 ≤ K := by
    apply le_trans _ q
    exact div_nonneg (mul_nonneg p.fro_nn p.co.fro_nn) (by positivity)
  apply le_of_mul_le_mul_right _ z
  linarith only [y,mul_le_mul_of_nonneg_left s u]

end Cols

end
end HexMesh.Cone.Trilinear.Shape

