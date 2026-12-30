import Cone.PolarCube
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {f : Walls} {v : Corner → Space} {s : ℝ}
def sign (c : Corner) := if xor (xor c.1 c.2.1) c.2.2 then (-1:ℝ) else 1

def tetra (v : Corner → Space) (p q r t : Corner) :=
  vol (hom (v p)) (hom (v q)) (hom (v r)) (hom (v t))

def sideTerm (v : Corner → Space) (p : Corner) (i : Axis) (t : Corner) :=
  sign p * tetra v p (changeBit p (after i)) (changeBit p (before i)) t

lemma sign_sign (c : Corner) : sgn (sign c) = parity c := by
  unfold sign parity; split <;> norm_num [sgn]

lemma positive {x : ℝ} (h : sgn x = 1) : 0 < x := by
  unfold sgn at h
  split at h
  · assumption
  split at h <;> simp at h

lemma side_pos (a : Supports f v) (hs : ∀ p, 0 < s * jac f p)
    (p : Corner) (i : Axis) (t : Corner) (diff : testBit t i ≠ testBit p i) :
    0 < s * sideTerm v p i t := by
  have y : 0 < val (orth f p i) (v t) := by
    have e := a t (i,testBit p i)
    rw [if_neg (show ¬OnSide t (i,testBit p i) from diff)] at e
    exact e
  apply positive
  unfold sideTerm tetra
  rw [sgn_mul,sgn_mul,sign_sign,a.signAt p i,sgn_pos y,mul_one,
    ←mul_assoc (parity p),parity_sq,one_mul,←sgn_mul,sgn_pos (hs _)]

def twin (p : Corner) (i : Axis) : Corner :=
  changeBit (changeBit p (after i)) (before i)

def insideTerm (v : Corner → Space) (p : Corner) :=
  sign p * tetra v p (twin p 0) (twin p 1) (twin p 2)

lemma twins (a : Supports f v) (p : Corner) (i : Axis) :
    val (orth f p i) (v (twin p i)) = 0 := by
  have y := a (twin p i) (i,testBit p i)
  rw [if_pos (show OnSide (twin p i) (i,testBit p i) by fin_cases i <;> rfl)] at y
  exact y

lemma other (a : Supports f v) (p : Corner) (i j : Axis) (ne : i ≠ j) :
    0 < val (orth f p i) (v (twin p j)) := by
  have y := a (twin p j) (i,testBit p i)
  have no : ¬ OnSide (twin p j) (i,testBit p i) := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | simp [OnSide,testBit,twin,changeBit,after,before]
  rw [if_neg no] at y
  exact y

lemma det_image (x y z t : Space) (p q r : Form)
    (hp : val p x = 0) (hq : val q x = 0) (hr : val r x = 0)
    (hy : val p y = 0) (hz : val q z = 0) (ht : val r t = 0) :
    det3 p q r * vol (hom x) (hom y) (hom z) (hom t) =
     val p z * val q t * val r y + val p t * val q y * val r z := by
  let row := fun a : Form => (⟨val a y-val a x,val a z-val a x,val a t-val a x,0⟩ : Form)
  have h : det3 p q r * det3 (diffPt x y) (diffPt x z) (diffPt x t) =
      det3 (row p) (row q) (row r) := by
    simp only [det3,row,diffPt,val]
    ring
  rw [vol_hom,h]
  simp only [det3,row,hp,hq,hr,hy,hz,ht]
  ring

lemma inside_pos (a : Supports f v) (hs : ∀ p, 0 < s * jac f p) (p : Corner) :
    0 < s * insideTerm v p := by
  have e := det_image (v p) (v (twin p 0)) (v (twin p 1)) (v (twin p 2))
    (orth f p 0) (orth f p 1) (orth f p 2) (a.atBit _ _) (a.atBit _ _) (a.atBit _ _)
    (twins a _ _) (twins a _ _) (twins a _ _)
  have n : 0 < det3 (orth f p 0) (orth f p 1) (orth f p 2) * tetra v p (twin p 0) (twin p 1) (twin p 2) := by
    unfold tetra
    rw [e]
    apply add_pos <;> apply mul_pos <;> try apply mul_pos
    all_goals exact other a _ _ _ (by decide)
  have z : sgn (det3 (orth f p 0) (orth f p 1) (orth f p 2)) =
      parity p * sgn (jac f p) := minor_orth f p 2
  apply positive
  unfold insideTerm
  rw [sgn_mul]
  have eq := sgn_pos (hs p)
  rw [sgn_mul] at eq
  have r := sgn_sq (a.jac_ne p)
  have y' := sgn_pos n
  rw [sgn_mul,z,mul_right_comm,←sign_sign,←sgn_mul] at y'
  calc
    _ = sgn s * sgn (jac f p) * (sgn (sign p * tetra v p (twin p 0) (twin p 1) (twin p 2)) * sgn (jac f p)) := by
      rw [mul_mul_mul_comm,r,mul_one]
    _ = 1 := by rw [eq,y',one_mul]

end
end HexMesh.Cone.Trilinear

