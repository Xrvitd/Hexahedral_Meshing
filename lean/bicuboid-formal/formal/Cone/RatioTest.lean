import Cone.Choices
import Cone.Coning

namespace HexMesh.Cone.Shell.Adaptive
open Proj
open scoped Classical
noncomputable section

/-- The condition is expressed using the given points alone. -/
def Ratio (p : Positions) (i : Face) (b : ℝ) :=
  let f := face i
  ∃ c d : ℝ, hom (p f.a) + c • hom (p f.c) = b • hom (p f.b) + d • hom (p f.d)

def Same (p : Positions) (i j : Face) := ∃ b : ℝ, Ratio p i b ∧ Ratio p j b

lemma unique (s : Shape) {b c d : ℝ}
    (h : hom s.A + c • hom s.C = b • hom s.B + d • hom s.D) : b = s.b := by
  have t : (s.c-c) • hom s.A + (c*s.b-s.c*b) • hom s.B +
      (c*s.d-s.c*d) • hom s.D + (0:ℝ) • hom s.O = 0 := by
    funext k
    have x := congrFun h k
    have y := congrFun s.diagonal k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at *
    linear_combination s.c*x - c*y
  obtain ⟨a,j,_,_⟩ := s.independent _ _ _ _ t
  rw [←sub_eq_zero.mp a] at j
  exact (mul_left_cancel₀ s.hc.ne' (sub_eq_zero.mp j)).symm

variable {p : Positions} {o : Space} {q : Face → Shape}

lemma checked (h : Ordered p o q) (i : Face) (b : ℝ) : Ratio p i b ↔ b = (q i).b := by
  unfold Ratio
  dsimp only
  rw [←h.a,←h.b,←h.c,←h.d]
  constructor
  · rintro ⟨c,d,u⟩
    exact unique _ u
  · rintro rfl
    exact ⟨_,_,(q i).diagonal⟩

theorem exact_test (h : Ordered p o q) (i j : Face) :
    Same p i j ↔ (q i).b = (q j).b := by
  simp [Same,checked h]

def choice (p : Positions) : Mask :=
  ⟨decide (Same p 0 1), decide (Same p 2 3), decide (Same p 4 5),
   decide (Same p 6 7), decide (Same p 8 9)⟩

def fee (go : Bool) : ℕ := if go then 58 else 167

def Mask.size (m : Mask) : ℕ := fee m.a + fee m.b + fee m.c + fee m.d + fee m.e
def Mask.count (m : Mask) : ℕ := m.a.toNat + m.b.toNat + m.c.toNat + m.d.toNat + m.e.toNat
def Mask.Allowed (m : Mask) (p : Positions) :=
  (m.a = true → Same p 0 1) ∧ (m.b = true → Same p 2 3) ∧ (m.c = true → Same p 4 5) ∧
  (m.d = true → Same p 6 7) ∧ (m.e = true → Same p 8 9)

lemma accepted (p : Positions) : (choice p).Allowed p := by simp [Mask.Allowed,choice]

theorem cost (m : Mask) : m.size + 109 * m.count = 835 := by
  have one (b : Bool) : fee b + 109 * b.toNat = 167 := by cases b <;> decide
  unfold Mask.size Mask.count
  have h₁ := one m.a; have h₂ := one m.b; have h₃ := one m.c
  have h₄ := one m.d; have h₅ := one m.e
  omega

end
end HexMesh.Cone.Shell.Adaptive
