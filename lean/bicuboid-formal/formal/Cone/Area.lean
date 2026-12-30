import Cone.Collapse
namespace HexMesh.Cone.Collar
open Shell
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2600
variable {a b c d o x : Space} {m : FormH}

lemma pos_oriented {t : ℝ} (h : sgn t ≠ 0) : 0 < (sgn t : ℝ)*t := by
  rcases lt_trichotomy t 0 with n|n|n
  · rw [sgn_neg n];simp [n]
  · simp [n] at h
  · rw [sgn_pos n];simp [n]

def area (x o a b : Space) := orient x a b o

private lemma triangle_sum (a b c x o : Space) :
    area x o a b - area x o c b - area x o a c = orient a b c o + orient x a b c := by
  simp only [area,orient,vol_hom,diffPt,det3]
  ring

lemma flat_area (nx : m (hom x) = 0) (na : m (hom a) = 0) (nb : m (hom b) = 0)
    (nc : m (hom c) = 0) (mo : m (hom o) ≠ 0)
    (nz : J a b c o ≠ 0) :
    area x o a b - area x o c b - area x o a c = orient a b c o := by
  have z := height (nzJ nz) m na nb nc mo (hom x)
  rw [nx,zero_mul] at z
  have eq := (mul_eq_zero.mp z).resolve_left mo
  rw [triangle_sum,show orient x a b c = 0 from by
    unfold orient; rw [swap₁,swap₂ (hom a) (hom x),swap₃ (hom a) (hom b) (hom x),eq]; ring,add_zero]

lemma quad_area (q : D a b c d) (nz : J a b d o ≠ 0)
    (nx : m (hom x) = 0) (na : m (hom a) = 0) (nb : m (hom b) = 0)
    (nc : m (hom c) = 0) (nd : m (hom d) = 0) (mo : m (hom o) ≠ 0) :
    0 < (J a b d o : ℝ) * (area x o a b - area x o c b + area x o c d - area x o a d) := by
  have s : J a b c o = J a b d o := q.third _
  have t : J a c d o = J a b d o := by
    unfold J orient
    rw [swap₁,swap₂ (hom c) (hom a)]; simp only [_root_.neg_neg]; rw [q.rot.rot.third,q.rot.next,q.next]
  have k := flat_area nx na nb nc mo (s.symm ▸ nz)
  have l := flat_area nx na nc nd mo (t.symm ▸ nz)
  rw [show area x o c d = -area x o d c from swap₂ _ _ _ _]
  have a₁ : 0 < (J a b c o : ℝ)*orient a b c o := pos_oriented (show J a b c o ≠ 0 from s.symm ▸ nz)
  have a₂ : 0 < (J a c d o : ℝ)*orient a c d o := pos_oriented (show J a c d o ≠ 0 from t.symm ▸ nz)
  rw [s,←k] at a₁
  rw [t,←l] at a₂
  linarith only [a₁,a₂]

variable {p : Positions}
theorem Admissible.thick (ad : Admissible p o)
    (flat : ∀ i, m (hom (p i)) = 0) (mo : m (hom o) ≠ 0) : False := by
  let f (i j : Id) := area (p 0) o (p i) (p j)
  let sum (i : Face) := (sense p o i : ℝ) *
    (f (face i).a (face i).b - f (face i).c (face i).b + f (face i).c (face i).d -
      f (face i).a (face i).d)
  have pos (i : Face) : 0 < sum i :=
    quad_area (ad.1 i) (ad.2.1 i) (flat 0) (flat _) (flat _) (flat _) (flat _) mo
  have eq : sum 0+sum 1+(sum 2+sum 3)+(sum 4+sum 5)+(sum 6+sum 7)+(sum 8+sum 9) = 0 := by
    unfold sum
    rw [show sense p o = fun i => winding i * sense p o 0 from funext ad.2.2]
    simp only [face,winding,Int.cast_mul,Int.cast_one,Int.cast_neg]
    ring
  linarith only [pos 0,pos 1,pos 2,pos 3,pos 4,pos 5,pos 6,pos 7,pos 8,pos 9,eq]
end
end HexMesh.Cone.Collar
