import Cone.Corners

/-! Transport to arbitrary actual coordinates. The independence hypothesis
    is the usual homogeneous form of affine independence of A,B,D,O.
    The only additional geometric data are the positive diagonal ratios. -/
namespace HexMesh.Cone
noncomputable section
open Set Proj

structure Base where
  A : Space
  B : Space
  D : Space
  O : Space
  independent : ∀ a b d o : ℝ,
    a • hom A + b • hom B + d • hom D + o • hom O = 0 →
    a=0 ∧ b=0 ∧ d=0 ∧ o=0

structure Shape extends Base where
  C : Space
  b : ℝ
  c : ℝ
  d : ℝ
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  diagonal : hom A + c • hom C = b • hom B + d • hom D


/-- A single red corner representative fixes the chart, with O of weight 1. -/
structure FrameData extends Shape where
  alpha : Scale

namespace Base
variable (p : Base) (a : Scale)

def build (b d : ℝ) : H →ₗ[ℝ] H where
  toFun v := (a.val * (v 3 - v 0 - v 1 - v 2)) • hom p.A +
    (a.val*b*v 0) • hom p.B + (a.val*d*v 1) • hom p.D + (v 2) • hom p.O
  map_add' _ _ := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' _ _ := by
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma oneToOne {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    Function.Injective (p.build a b d) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v h
  obtain ⟨h3,h0,h1,h2⟩ := p.independent (a.val * (v 3 - v 0 - v 1 - v 2)) (a.val*b*v 0) (a.val*d*v 1) (v 2) h
  have e0 := (mul_eq_zero.mp h0).resolve_left (mul_pos a.pos hb).ne'
  have e1 := (mul_eq_zero.mp h1).resolve_left (mul_pos a.pos hd).ne'
  have e2 := (mul_eq_zero.mp h3).resolve_left a.pos.ne'
  have e3 : v 3 = 0 := by linarith only [e0,e1,h2,e2]
  funext i
  fin_cases i <;> first | exact e0 | exact e1 | exact h2 | exact e3

def map4 {b d : ℝ} (hb : 0 < b) (hd : 0 < d) : Chart :=
  LinearEquiv.ofBijective (p.build a b d)
    ⟨p.oneToOne a hb hd,LinearMap.surjective_of_injective (p.oneToOne a hb hd)⟩

variable {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
lemma map4_eq (v : H) : p.map4 a hb hd v = (a.val * (v 3-v 0-v 1-v 2)) • hom p.A +
    (a.val*b*v 0) • hom p.B + (a.val*d*v 1) • hom p.D + (v 2) • hom p.O := rfl

lemma atA : p.map4 a hb hd (hom a0) = a.val • hom p.A := by
  rw [map4_eq]
  change (a.val*(1-0-0-0:ℝ)) • _ + (a.val*b*0) • _ + (a.val*d*0) • _ + (0:ℝ) • _ = _
  simp
lemma atB : p.map4 a hb hd (hom b0) = (a.val*b) • hom p.B := by
  rw [map4_eq]
  change (a.val*(1-1-0-0:ℝ)) • _ + (a.val*b*1) • _ + (a.val*d*0) • _ + (0:ℝ) • _ = _
  simp
lemma atD : p.map4 a hb hd (hom d0) = (a.val*d) • hom p.D := by
  rw [map4_eq]
  change (a.val*(1-0-1-0:ℝ)) • _ + (a.val*b*0) • _ + (a.val*d*1) • _ + (0:ℝ) • _ = _
  simp
lemma atO : p.map4 a hb hd (hom o0) = (1:ℝ) • hom p.O := by
  rw [map4_eq]
  change (a.val*(1-0-0-1:ℝ)) • _ + (a.val*b*0) • _ + (a.val*d*0) • _ + (1:ℝ) • _ = _
  simp

end Base

lemma map_corner {L : Chart} {x y : Space} {r : ℝ} (hr : 0 < r) (h : L (hom x) = r • hom y) :
    x ∈ good L ∧ act L x = y := by
  constructor
  · change 0 < L (hom x) 3
    rw [h]
    change 0 < r*1
    rwa [mul_one]
  · unfold act
    rw [h,drop_scale _ hr,drop_hom]

namespace FrameData
variable (p : FrameData)
def chart := p.map4 p.alpha p.hb p.hd
def corners : Set Space := {p.A,p.B,p.C,p.D,p.O}
def solid : Set Space := convexHull ℝ p.corners

lemma atC : p.chart (hom c0) = (p.alpha.val*p.c) • hom p.C := by
  rw [chart,Base.map4_eq]
  change (p.alpha.val*(1-1-1-0:ℝ)) • hom p.A + (p.alpha.val*p.b*1) • hom p.B +
    (p.alpha.val*p.d*1) • hom p.D + (0:ℝ) • hom p.O = _
  rw [mul_one,mul_one,zero_smul,add_zero,add_assoc, mul_smul _ p.b, mul_smul _ p.d,
    ←smul_add,←p.diagonal,smul_add,mul_smul _ p.c]
  simp

lemma cornerFacts :
    {a0,b0,c0,d0,o0} ⊆ good p.chart ∧ act p.chart '' {a0,b0,c0,d0,o0} = p.corners := by
  have a := map_corner p.alpha.pos (p.atA p.alpha p.hb p.hd)
  have b := map_corner (mul_pos p.alpha.pos p.hb) (p.atB p.alpha p.hb p.hd)
  have c := map_corner (mul_pos p.alpha.pos p.hc) p.atC
  have d' := map_corner (mul_pos p.alpha.pos p.hd) (p.atD p.alpha p.hb p.hd)
  have o := map_corner zero_lt_one (p.atO p.alpha p.hb p.hd)
  constructor
  · intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact a.1
    · exact b.1
    · exact c.1
    · exact d'.1
    · exact o.1
  · unfold chart at c
    simp only [image_insert_eq,image_singleton, c.2, chart, a.2,b.2,d'.2,o.2,corners]

lemma positive : squareCone ⊆ good p.chart := by
  rw [square_hull]
  exact convexHull_min p.cornerFacts.1 (region _)

lemma domain : act p.chart '' squareCone = p.solid := by
  rw [square_hull,image_hull p.chart p.cornerFacts.1,p.cornerFacts.2]
  rfl

end FrameData

end
end HexMesh.Cone
