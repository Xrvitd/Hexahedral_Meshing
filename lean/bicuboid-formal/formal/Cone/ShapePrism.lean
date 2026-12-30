import Cone.ShapeWall

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

namespace Prism
/-- Four points in the plane Y=0 and four in X=0. The edge
with x=z=0 is short compared with its neighbours. -/
def cell (t : ℝ) : Corner → Space
  | (false,false,false) => ![6*t,0,0]
  | (false,false,true) => ![6*t+3*t^2,0,3*t]
  | (true,false,false) => ![6*t+3*t^2,0,-3*t]
  | (true,false,true) => ![6*t+6*t^2,0,0]
  | (false,true,false) => ![0,6*t,0]
  | (false,true,true) => ![0,6*t+3*t^2,3*t]
  | (true,true,false) => ![0,4*t+2*t^2,2-2*t]
  | (true,true,true) => ![0,4*t+4*t^2,2+2*t]

def walls (t : ℝ) : Walls := fun i b =>
  if i=0 then (if b then ⟨1,2,-t,-6*t*(1+t)⟩ else ⟨1,1,-t,-6*t⟩) else
  if i=1 then (if b then ⟨-1,0,0,0⟩ else ⟨0,1,0,0⟩) else
  if b then ⟨1,1,t,-6*t*(1+t)⟩ else ⟨1,1,t,-6*t⟩

theorem frame {u : ℝ} (h : 0 ≤ u) : Frame (walls (6+u)) (cell (6+u)) := by
  constructor
  · refine ⟨1,?_⟩
    rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> norm_num [jac,det3,walls,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide] <;>
      ring_nf <;> nlinarith only [h,sq_nonneg u]
  · rintro ⟨i,j,k⟩ ⟨a,b⟩
    fin_cases a <;> cases i <;> cases j <;> cases k <;> cases b <;>
      norm_num [OnSide,testBit,inward,negRow,val,cell,walls] <;>
      ring_nf <;> nlinarith only [h,sq_nonneg u]

lemma not_flat {u : ℝ} (h : 0 ≤ u) (i j k : Bool) :
    (atCorner (cell (6+u)) i j k).volume ≠ 0 := by
  rw [←at_bit,volume_gradient]
  exact nonzero _ _ _ _ (signed (frame h)) (bit_mem _) (bit_mem _) (bit_mem _)
end Prism

def diffTest (p : Cols) (K : ℝ) :=
  K^2 * (9*p.volume^2) - p.pairing p * p.co.pairing p.co
lemma sign_diff (p : Cols) (K : ℝ) (h : p.volume ≠ 0) :
    diffTest p K = (K^2-p.condition^2)*(9*p.volume^2) := by
  rw [diffTest,Cols.condition,div_pow,mul_pow,mul_pow,Cols.fro_sq,Cols.fro_sq,sq_abs]
  field_simp
  ring
lemma improves (p : Cols) {K : ℝ} (k : 0 < K) (h : p.volume ≠ 0)
    (q : 0 < diffTest p K) : p.condition < K := by
  rw [sign_diff p K h] at q
  have u := pos_of_mul_pos_left q (by positivity)
  exact lt_of_abs_lt ((sq_lt_sq.mp (sub_pos.mp u)).trans_eq (abs_of_pos k))
lemma exceeds (p : Cols) {K : ℝ} (h : p.volume ≠ 0)
    (q : 0 < -diffTest p K) : K < p.condition := by
  rw [sign_diff p K h,←neg_mul,neg_sub] at q
  have u := pos_of_mul_pos_left q (by positivity)
  have a : 0 ≤ p.condition := div_nonneg (mul_nonneg p.fro_nn p.co.fro_nn) (by positivity)
  exact lt_of_abs_lt ((sq_lt_sq.mp (sub_pos.mp u)).trans_eq (abs_of_nonneg a))

end
end HexMesh.Cone.Trilinear.Shape

