import Cone.Poly
namespace HexMesh.Cone
abbrev R := Row P

def opposite (a : R) : R := ⟨neg a.x,neg a.y,neg a.z,neg a.w⟩
def dot (a b : R) : P :=
  combine (combine (times a.x b.x) (times a.y b.y))
    (combine (times a.z b.z) (times a.w b.w))
def minor (a b c : R) : P :=
  combine (minus (times a.x (minus (times b.y c.z) (times b.z c.y)))
    (times a.y (minus (times b.x c.z) (times b.z c.x))))
    (times a.z (minus (times b.x c.y) (times b.y c.x)))

structure Port where
  id : ℕ
  rev : Bool
  other : ℕ
  side : Side

structure Box where
  atCorner : Corner → ℕ
  wall : Side → Port

def eight (p q r s t u v w : ℕ) : Corner → ℕ
  | (false,false,false) => p
  | (true,false,false) => q
  | (true,true,false) => r
  | (false,true,false) => s
  | (false,false,true) => t
  | (true,false,true) => u
  | (true,true,true) => v
  | (false,true,true) => w

def six (a b c d e f : Port) (s : Side) : Port :=
  if s.1.val == 0 then (if s.2 then b else a) else
  if s.1.val == 1 then (if s.2 then d else c) else
  (if s.2 then f else e)

structure Table where
  n : ℕ
  b : ℕ
  pts : ℕ → R
  plane : ℕ → R
  box : ℕ → Box
  skin : ℕ → ℕ × Side × ℕ

namespace Table
variable (d : Table)

def v (i : ℕ) (c : Corner) : R := d.pts ((d.box i).atCorner c)
def p (i : ℕ) (s : Side) := (d.box i).wall s
def w (i : ℕ) (s : Side) : R :=
  if (d.p i s).rev then opposite (d.plane (d.p i s).id) else d.plane (d.p i s).id
def oriented (i : ℕ) (s : Side) : R := if s.2 then opposite (d.w i s) else d.w i s

def face (i : ℕ) (s : Side) : Set ℕ := (d.box i).atCorner '' {c | OnSide c s}

def faceIn (i : ℕ) (s : Side) (j : ℕ) (t : Side) : Prop :=
  ∀ c : Corner, OnSide c s → ∃ a : Corner, OnSide a t ∧ (d.box i).atCorner c = (d.box j).atCorner a

instance (i : ℕ) (s : Side) (j : ℕ) (t : Side) :
    Decidable (d.faceIn i s j t) := by unfold faceIn; infer_instance

def seam (i : ℕ) (s : Side) : Prop :=
  let r := d.p i s
  if r.other < d.n then
    let q := d.p r.other r.side
    i ≠ r.other ∧ q.other = i ∧ q.side = s ∧ q.id = r.id ∧ q.rev = !r.rev ∧
    d.faceIn i s r.other r.side
  else
    r.other < d.n + d.b ∧ r.rev = false ∧ d.skin (r.other-d.n) = (i,s,r.id)

instance (i : ℕ) (s : Side) : Decidable (d.seam i s) := by
  unfold seam
  dsimp only
  split <;> infer_instance

def exposed (k : ℕ) : Prop :=
  let t := d.skin k
  t.1 < d.n ∧ (d.p t.1 t.2.1).other = d.n + k

instance (k : ℕ) : Decidable (d.exposed k) := by
  unfold exposed
  infer_instance

/-- The support relations force the three incident normals to be
linearly independent throughout the positive orthant. Only the sign
at the all-ones point needs a determinant computation. -/
def atOne (p : P) := (p.map Term.k).sum
def integer (r : R) : Row ℤ := ⟨atOne r.x,atOne r.y,atOne r.z,atOne r.w⟩

def cube (i : ℕ) : Prop :=
  ∀ c : Corner, pos (d.v i c).w = true ∧
    0 < det3 (integer (d.oriented i (0,c.1))) (integer (d.oriented i (1,c.2.1))) (integer (d.oriented i (2,c.2.2))) ∧
    ∀ s : Side, if OnSide c s then zero (dot (d.w i s) (d.v i c)) = true
               else pos (dot (d.w i s) (d.v i c)) = true

def ok (i : ℕ) : Prop := d.cube i ∧ ∀ s : Side, d.seam i s
instance (i : ℕ) : Decidable (d.cube i) := by unfold cube; infer_instance
instance (i : ℕ) : Decidable (d.ok i) := by unfold ok; infer_instance

def Valid : Prop := (∀ i : Fin d.n, d.ok i.val) ∧ (∀ k : Fin d.b, d.exposed k.val)
end Table
end HexMesh.Cone
