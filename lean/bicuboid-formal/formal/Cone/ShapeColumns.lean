import Cone.ScaledBound

namespace HexMesh.Cone.Trilinear.Shape
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600

/- Euclidean Frobenius condition number, normalized to one on cubes.
We use column vectors to avoid the sup norm on the raw function type. -/
structure Cols where
  a : Space
  b : Space
  c : Space

def dot (p q : Space) := p 0*q 0+p 1*q 1+p 2*q 2
def cross (a b : Space) : Space :=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]

namespace Cols
def pairing (p q : Cols) := dot p.a q.a+dot p.b q.b+dot p.c q.c
def sizes (p : Cols) : Space := ![euclid p.a,euclid p.b,euclid p.c]
def fro (p : Cols) := euclid p.sizes
def co (p : Cols) : Cols := ⟨cross p.b p.c,cross p.c p.a,cross p.a p.b⟩
def volume (p : Cols) := triple p.a p.b p.c
def condition (p : Cols) := p.fro*p.co.fro/(3*|p.volume|)
lemma fro_nn (p : Cols) : 0 ≤ p.fro := euclid_nn _
lemma fro_sq (p : Cols) : p.fro^2 = p.pairing p := by
  rw [fro,euclid_sq]
  change euclid p.a^2+euclid p.b^2+euclid p.c^2=_
  rw [euclid_sq,euclid_sq,euclid_sq];simp only [pairing,dot,sq]
lemma schwarz (p q : Cols) : p.pairing q ≤ p.fro*q.fro := by
  apply le_trans _ (inner_le p.sizes q.sizes)
  exact add_le_add (add_le_add (inner_le p.a q.a) (inner_le p.b q.b)) (inner_le p.c q.c)

/-- The transposed cofactor matrix is the inverse after division
by the determinant. This also gives the sharp minimum value one. -/
lemma dual (p : Cols) :
    dot p.co.a p.a=p.volume ∧ dot p.co.a p.b=0 ∧ dot p.co.a p.c=0 ∧
    dot p.co.b p.a=0 ∧ dot p.co.b p.b=p.volume ∧ dot p.co.b p.c=0 ∧
    dot p.co.c p.a=0 ∧ dot p.co.c p.b=0 ∧ dot p.co.c p.c=p.volume := by
  simp [dot,co,cross,volume,triple]
  all_goals repeat' first | constructor | ring1

lemma at_least_one {p : Cols} (hp : 0 < p.volume) : 1 ≤ p.condition := by
  have a := p.co.schwarz p
  rw [pairing,p.dual.1,p.dual.2.2.2.2.1,p.dual.2.2.2.2.2.2.2.2] at a
  unfold condition;rw [abs_of_pos hp]
  exact (one_le_div (by positivity : 0 < 3*p.volume)).mpr (by linarith)

def plus (p q : Cols) : Cols := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
lemma pair_plus (p q r : Cols) :
    p.pairing (q.plus r)=p.pairing q+p.pairing r := by
  simp [pairing,dot,plus];ring
end Cols

def gradient (v : Corner → Space) (x y z : ℝ) : Cols :=
  ⟨blend y (fun e => blend z (dx v e)),
   blend x (fun b => blend z (dy v b)),
   blend x (fun d => blend y (dz v d))⟩

def kappa (v : Corner → Space) (x y z : ℝ) :=
  (gradient v x y z).condition

lemma volume_gradient (v : Corner → Space) (x y z : ℝ) :
    (gradient v x y z).volume = jacobian v x y z := rfl

end
end HexMesh.Cone.Trilinear.Shape

