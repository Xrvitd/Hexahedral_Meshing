import Cone.Volume

/-! Read the orientation of any face at any of its four corners. -/
namespace HexMesh.Cone
noncomputable section

def changeBit (c : Corner) (i : Axis) : Corner :=
  ![(!c.1,c.2), (c.1,!c.2.1,c.2.2), (c.1,c.2.1,!c.2.2)] i
def after (i : Axis) : Axis := ![1,2,0] i
def before (i : Axis) : Axis := ![2,0,1] i
def orth (f : Walls) (c : Corner) (i : Axis) := inward f (i,testBit c i)
def parity (c : Corner) : ℤ := if xor (xor c.1 c.2.1) c.2.2 then -1 else 1

lemma parity_sq (c : Corner) : parity c * parity c = 1 := by
  unfold parity; split <;> norm_num

lemma minor_orth (f : Walls) (c : Corner) (i : Axis) :
    sgn (det3 (orth f c (after i)) (orth f c (before i)) (orth f c i)) =
      parity c * sgn (jac f c) := by
  let e := fun b : Bool => if b then (-1:ℝ) else 1
  have eq : det3 (orth f c (after i)) (orth f c (before i)) (orth f c i) =
      (e c.1 * e c.2.1 * e c.2.2) * jac f c := by
    rcases c with ⟨_|_,_|_,_|_⟩ <;> fin_cases i <;>
      simp [orth,inward,testBit,after,before,negRow,det3,jac,e] <;> ring
  rw [eq,sgn_mul]
  congr 1
  rcases c with ⟨_|_,_|_,_|_⟩ <;> norm_num [e,sgn,parity]

lemma vol_cross (x y z t : Space) (p q r : Form)
    (ep : val p x = 0) (eq : val q x = 0) (er : val r x = 0)
    (ey : val q y = 0) (ez : val p z = 0)
    (ry : val r y = 0) (rz : val r z = 0) :
    det3 p q r * vol (hom x) (hom y) (hom z) (hom t) =
      val p y * val q z * val r t := by
  let row := fun a : Form => (⟨val a y-val a x,val a z-val a x,val a t-val a x,0⟩ : Form)
  have h : det3 p q r * det3 (diffPt x y) (diffPt x z) (diffPt x t) =
      det3 (row p) (row q) (row r) := by
    simp only [det3,row,diffPt,val]
    ring
  rw [vol_hom,h]
  simp [det3,row,ep,eq,er,ey,ez,ry,rz,mul_assoc]

variable {f : Walls} {v : Corner → Space}
lemma Supports.atBit (h : Supports f v) (c : Corner) (i : Axis) :
    val (orth f c i) (v c) = 0 := by
  have e := h c (i,testBit c i)
  rw [if_pos (show OnSide c (i,testBit c i) from rfl)] at e
  exact e
lemma Supports.bitstep (h : Supports f v) (c : Corner) (i : Axis) :
    0 < val (orth f c i) (v (changeBit c i)) := by
  have e := h (changeBit c i) (i,testBit c i)
  have no : ¬OnSide (changeBit c i) (i,testBit c i) := by
    fin_cases i <;> simp [OnSide,changeBit,testBit]
  rw [if_neg no] at e
  exact e
lemma Supports.bitother (h : Supports f v) (c : Corner) {i j : Axis} (ne : i ≠ j) :
    val (orth f c i) (v (changeBit c j)) = 0 := by
  have e := h (changeBit c j) (i,testBit c i)
  have yes : OnSide (changeBit c j) (i,testBit c i) := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne rfl).elim
  rw [if_pos yes] at e
  exact e

lemma Supports.signAt (h : Supports f v) (c : Corner) (i : Axis) (x : Space) :
    sgn (vol (hom (v c)) (hom (v (changeBit c (after i)))) (hom (v (changeBit c (before i)))) (hom x)) =
      (parity c * sgn (jac f c)) * sgn (val (orth f c i) x) := by
  have d1 : before i ≠ after i := by fin_cases i <;> decide
  have d2 : i ≠ after i := by fin_cases i <;> decide
  have d3 : i ≠ before i := by fin_cases i <;> decide
  have e := congrArg sgn (vol_cross (v c) (v (changeBit c (after i))) (v (changeBit c (before i))) x
    (orth f c (after i)) (orth f c (before i)) (orth f c i)
    (h.atBit _ _) (h.atBit _ _) (h.atBit _ _)
    (h.bitother _ d1) (h.bitother _ d1.symm) (h.bitother _ d2) (h.bitother _ d3))
  rw [sgn_mul,minor_orth,sgn_mul,sgn_pos (mul_pos (h.bitstep c _) (h.bitstep c _)),one_mul] at e
  rw [←e,←mul_assoc,mul_mul_mul_comm (parity c),parity_sq,sgn_sq (h.jac_ne c),one_mul,one_mul]

lemma Supports.signCorner (h : Supports f v) (c : Corner) :
    sgn (vol (hom (v c)) (hom (v (changeBit c 0))) (hom (v (changeBit c 1))) (hom (v (changeBit c 2)))) =
      parity c * sgn (jac f c) := by
  have e := h.signAt c 2 (v (changeBit c 2))
  rw [sgn_pos (h.bitstep _ _),mul_one] at e
  exact e

namespace Proj
def moved (L : Chart) (g : Form) : Form := (push L g).choose
lemma at_moved (L : Chart) (g : Form) {x : Space} (hx : x ∈ good L) :
    val (moved L g) (act L x) = (d L x)⁻¹ * val g x := (push L g).choose_spec x hx

def shift (L : Chart) (f : Walls) : Walls := fun i b => moved L (f i b)
lemma shift_eval (L : Chart) (f : Walls) (s : Side) {x : Space} (hx : x ∈ good L) :
    val (inward (shift L f) s) (act L x) = (d L x)⁻¹ * val (inward f s) x := by
  rcases s with ⟨i,_|_⟩ <;> simp [inward,shift,at_moved L _ hx]

variable (L : Chart) (hv : ∀ c, v c ∈ good L)
include hv
lemma supports (h : Supports f v) : Supports (shift L f) (act L ∘ v) := by
  intro c s
  simp only [Function.comp_apply, shift_eval L _ _ (hv c)]
  have e := h c s
  split at e <;> rename_i eq
  · rw [if_pos eq,e,mul_zero]
  · rw [if_neg eq]; exact mul_pos (inv_pos.mpr (hv c)) e
lemma shift_sign (h : Supports f v) (c : Corner) :
    sgn (jac (shift L f) c) = chirality L * sgn (jac f c) := by
  have e := (supports L hv h).signCorner c
  simp only [Function.comp_apply] at e
  rw [vol_act L (hv _) (hv _) (hv _) (hv _),h.signCorner] at e
  have e' := congrArg (fun z => parity c * z) e.symm
  dsimp only at e'
  rw [←mul_assoc,parity_sq,one_mul,mul_left_comm (parity c),←mul_assoc (parity c),parity_sq,one_mul] at e'
  exact e'

lemma moved_frame (h : Supports f v) (hp : ∀ c, 0 < jac f c) :
    Frame (shift L f) (act L ∘ v) := by
  refine ⟨⟨LinearMap.det L.toLinearMap,fun c => ?_⟩,supports L hv h⟩
  have e : sgn (LinearMap.det L.toLinearMap * jac (shift L f) c) = 1 := by
    rw [sgn_mul,shift_sign L hv h,sgn_pos (hp _),mul_one]
    exact sgn_sq (chart_ne L)
  unfold sgn at e
  split at e
  · assumption
  split at e <;> norm_num at e
end Proj
end
end HexMesh.Cone
