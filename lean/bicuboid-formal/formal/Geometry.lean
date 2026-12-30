import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Cramer's rule for a hexahedron with six planar supporting faces.
The proof works on the entire (closed) intersection, including its edges.
-/

namespace HexMesh

abbrev Space := Fin 3 → ℝ
abbrev Axis := Fin 3
abbrev Corner := Bool × Bool × Bool
abbrev Side := Axis × Bool

/-- Coefficients of an affine function, or homogeneous point coordinates. -/
structure Row (R : Type) where
  x : R
  y : R
  z : R
  w : R
  deriving DecidableEq, Repr, Inhabited

def det3 {R : Type} [CommRing R] (p q r : Row R) : R :=
  p.x * (q.y * r.z - q.z * r.y) - p.y * (q.x * r.z - q.z * r.x)
    + p.z * (q.x * r.y - q.y * r.x)

def testBit (c : Corner) (i : Axis) : Bool :=
  ![c.1, c.2.1, c.2.2] i

noncomputable section

abbrev Form := Row ℝ

def val (p : Form) (v : Space) : ℝ :=
  p.x * v 0 + p.y * v 1 + p.z * v 2 + p.w

def linearMix (s t : ℝ) (p q : Form) : Form :=
  ⟨s*p.x+t*q.x, s*p.y+t*q.y, s*p.z+t*q.z, s*p.w+t*q.w⟩

lemma val_mix (s t : ℝ) (p q : Form) (v : Space) :
    val (linearMix s t p q) v = s * val p v + t * val q v := by
  simp only [val, linearMix]
  ring

lemma val_blend (p : Form) (x y : Space) (s t : ℝ) (h : s + t = 1) :
    val p (s • x + t • y) = s * val p x + t * val p y := by
  simp only [val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show t = 1 - s by linarith]
  ring

lemma nonneg_hull {p : Form} {U : Set Space} (h : ∀ v ∈ U, 0 ≤ val p v)
    {x : Space} (hx : x ∈ convexHull ℝ U) : 0 ≤ val p x := by
  have hconv : Convex ℝ {v | 0 ≤ val p v} := by
    intro u hu v hv s t hs ht he
    change 0 ≤ val p _
    rw [val_blend _ _ _ _ _ he]
    exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)
  exact convexHull_min (t := {v | 0 ≤ val p v}) (fun v hv => h v hv) hconv hx

def four (a b c p : Form) : ℝ :=
  det3 a b c * p.w - det3 a b p * c.w + det3 a c p * b.w - det3 b c p * a.w

lemma four_at (a b c p : Form) (v : Space)
    (ha : val a v = 0) (hb : val b v = 0) (hc : val c v = 0) :
    four a b c p = det3 a b c * val p v := by
  unfold val at *
  unfold four det3
  rw [show a.w = -(a.x * v 0 + a.y * v 1 + a.z * v 2) by linarith only [ha],
    show b.w = -(b.x * v 0 + b.y * v 1 + b.z * v 2) by linarith only [hb],
    show c.w = -(c.x * v 0 + c.y * v 1 + c.z * v 2) by linarith only [hc]]
  ring

lemma four_left (a b c d p : Form) (s t : ℝ) :
    four (linearMix s t a d) b c p = s * four a b c p + t * four d b c p := by
  simp only [four, det3, linearMix]
  ring

lemma four_middle (a b c d p : Form) (s t : ℝ) :
    four a (linearMix s t b d) c p = s * four a b c p + t * four a d c p := by
  simp only [four, det3, linearMix]
  ring

lemma four_right (a b c d p : Form) (s t : ℝ) :
    four a b (linearMix s t c d) p = s * four a b c p + t * four a b d p := by
  simp only [four, det3, linearMix]
  ring

abbrev Walls := Axis → Bool → Form

def through (f : Walls) (r : Axis → Bool → ℝ) (i : Axis) : Form :=
  linearMix (r i false) (r i true) (f i false) (f i true)

def jac (f : Walls) (c : Corner) : ℝ := det3 (f 0 c.1) (f 1 c.2.1) (f 2 c.2.2)

def coeff (f : Walls) (r : Axis → Bool → ℝ) (c : Corner) : ℝ :=
  r 0 c.1 * r 1 c.2.1 * r 2 c.2.2 * jac f c

lemma four_corners (f : Walls) (v : Corner → Space)
    (on : ∀ c i, val (f i (testBit c i)) (v c) = 0)
    (r : Axis → Bool → ℝ) (p : Form) :
    four (through f r 0) (through f r 1) (through f r 2) p =
      ∑ c : Corner, coeff f r c * val p (v c) := by
  have h (c : Corner) : four (f 0 c.1) (f 1 c.2.1) (f 2 c.2.2) p =
      jac f c * val p (v c) := by
    exact four_at _ _ _ _ (v c) (on c 0) (on c 1) (on c 2)
  have eq (c : Corner) : coeff f r c * val p (v c) =
      r 0 c.1 * r 1 c.2.1 * r 2 c.2.2 * four (f 0 c.1) (f 1 c.2.1) (f 2 c.2.2) p := by
    rw [h, coeff, mul_assoc]
  simp only [through, four_left, four_middle, four_right, eq, Fintype.sum_prod_type,
    Fintype.sum_bool]
  ring


def negRow (p : Form) : Form := ⟨-p.x, -p.y, -p.z, -p.w⟩

@[simp] lemma eval_neg (p : Form) (x : Space) : val (negRow p) x = -val p x := by
  simp only [negRow, val]
  ring

def inward (f : Walls) (s : Side) : Form :=
  if s.2 then negRow (f s.1 true) else f s.1 false

def OnSide (c : Corner) (s : Side) : Prop := testBit c s.1 = s.2

instance (c : Corner) (s : Side) : Decidable (OnSide c s) := by
  unfold OnSide
  infer_instance

/-- Each corner lies on its three labelled faces and strictly behind the others.
The same orientation of each pair of parallel or nonparallel coordinate walls
gives determinants with one common strict sign at all corners. This
permits an orientation-reversing change of coordinates. -/
structure Frame (f : Walls) (v : Corner → Space) : Prop where
  det : ∃ s : ℝ, ∀ c, 0 < s * jac f c
  walls : ∀ c s, if OnSide c s then val (inward f s) (v c) = 0
    else 0 < val (inward f s) (v c)

def body (v : Corner → Space) : Set Space := convexHull ℝ (Set.range v)
def part (v : Corner → Space) (F : Corner → Prop) : Set Space :=
  convexHull ℝ (v '' {c | F c})

variable {f : Walls} {v : Corner → Space} {x : Space}

lemma Frame.on (H : Frame f v) (c : Corner) (i : Axis) :
    val (f i (testBit c i)) (v c) = 0 := by
  have h := H.walls c (i,testBit c i)
  rw [if_pos (show OnSide c (i,testBit c i) from rfl)] at h
  cases e : testBit c i <;> simpa [inward,e] using h

lemma Frame.side (H : Frame f v) (c : Corner) (s : Side) :
    0 ≤ val (inward f s) (v c) ∧ (val (inward f s) (v c) = 0 ↔ OnSide c s) := by
  have h := H.walls c s
  split at h
  · exact ⟨le_of_eq h.symm, iff_of_true h ‹_›⟩
  · exact ⟨h.le, iff_of_false (ne_of_gt h) ‹_›⟩

lemma Frame.half (H : Frame f v) (hx : x ∈ body v) (s : Side) :
    0 ≤ val (inward f s) x := by
  refine nonneg_hull ?_ hx
  rintro _ ⟨c,rfl⟩
  exact (H.side c s).1

lemma blend_planes (f : Walls) (h : ∀ s, 0 ≤ val (inward f s) x) :
    ∃ r : Axis → Bool → ℝ,
      (∀ i b, 0 ≤ r i b) ∧ (∀ i, ∃ b, 0 < r i b) ∧ (∀ i, val (through f r i) x = 0) ∧
      (∀ i z, 0 < val (inward f (i,!z)) x → 0 < r i z) := by
  let a := fun i => val (f i false) x
  let b := fun i => -val (f i true) x
  have ha (i : Axis) : 0 ≤ a i := h (i,false)
  have hb (i : Axis) : 0 ≤ b i := by simpa [b,inward] using h (i,true)
  let r (i : Axis) (z : Bool) := if z then a i else if a i = 0 then 1 else b i
  refine ⟨r,?_,?_,?_,?_⟩
  · intro i z
    dsimp [r]
    split_ifs <;> first | exact ha i | exact hb i | exact zero_le_one
  · intro i
    by_cases e : a i = 0
    · exact ⟨false,by simp [r,e]⟩
    · exact ⟨true,lt_of_le_of_ne (ha i) (Ne.symm e)⟩
  · intro i
    rw [through, val_mix]
    change r i false * a i + r i true * val (f i true) x = 0
    by_cases e : a i = 0 <;> simp [r, e, b]
    ring
  · intro i z hz
    cases z
    · have hh : 0 < b i := by simpa [inward,b] using hz
      by_cases e : a i = 0 <;> simp [r,e,hh]
    · exact hz

/-- A formula for nonnegative barycentric coordinates on the six halfspaces. -/
lemma Frame.weights (H : Frame f v) (hx : ∀ s, 0 ≤ val (inward f s) x) :
    ∃ w : Corner → ℝ, (∀ c, (∀ i, 0 < val (inward f (i,!testBit c i)) x) → 0 < w c) ∧
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
      ∀ p : Form, ∑ c, w c * val p (v c) = val p x := by
  obtain ⟨r,hr,hpos,hzero,hstrict⟩ := blend_planes f hx
  obtain ⟨s,hs⟩ := H.det
  let u := fun c : Corner => s * coeff f r c
  have su (c : Corner) : u c = r 0 c.1 * r 1 c.2.1 * r 2 c.2.2 * (s * jac f c) := by
    unfold u coeff
    ring
  have hu (c : Corner) : 0 ≤ u c := by
    rw [su]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hr 0 _) (hr 1 _)) (hr 2 _)) (hs c).le
  let D := ∑ c, u c
  have hD : 0 < D := by
    obtain ⟨i,hi⟩ := hpos 0
    obtain ⟨j,hj⟩ := hpos 1
    obtain ⟨k,hk⟩ := hpos 2
    exact Finset.sum_pos' (fun c _ => hu c)
      ⟨(i,j,k), Finset.mem_univ _, by rw [su]; exact mul_pos (mul_pos (mul_pos hi hj) hk) (hs _)⟩
  have eq (p : Form) :
      ∑ c, u c * val p (v c) =
      s * det3 (through f r 0) (through f r 1) (through f r 2) * val p x := by
    unfold u
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← four_at _ _ _ p x (hzero 0) (hzero 1) (hzero 2), four_corners f v H.on]
  have de : s * det3 (through f r 0) (through f r 1) (through f r 2) = D := by
    simpa only [val,zero_mul, add_zero,zero_add,mul_one] using (eq ⟨0,0,0,1⟩).symm
  refine ⟨fun c => D⁻¹ * u c, ?_, fun c => mul_nonneg (inv_nonneg.mpr hD.le) (hu c),?_,?_⟩
  · intro c hc
    change 0 < D⁻¹ * u c
    rw [su]
    exact mul_pos (inv_pos.mpr hD) (mul_pos (mul_pos
      (mul_pos (hstrict 0 c.1 (hc 0)) (hstrict 1 c.2.1 (hc 1))) (hstrict 2 c.2.2 (hc 2))) (hs c))
  · rw [← Finset.mul_sum, show ∑ c, u c = D from rfl, inv_mul_cancel₀ hD.ne']
  · intro p
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq, de, inv_mul_cancel_left₀ hD.ne']

lemma combination_mem {w : Corner → ℝ} (hw : ∀ c, 0 ≤ w c) (hs : ∑ c, w c = 1)
    (he : ∀ p : Form, ∑ c, w c * val p (v c) = val p x)
    (P : Corner → Prop) (hp : ∀ c, w c ≠ 0 → P c) : x ∈ part v P := by
  classical
  have hx : ∑ c, w c • v c = x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    fin_cases i
    · simpa [val] using he ⟨1,0,0,0⟩
    · simpa [val] using he ⟨0,1,0,0⟩
    · simpa [val] using he ⟨0,0,1,0⟩
  let S := Finset.univ.filter fun c => w c ≠ 0
  have skip (c : Corner) (hn : c ∉ S) : w c = 0 := by simpa [S] using hn
  have hs' : ∑ c ∈ S, w c = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) (fun c _ h => skip c h)).trans hs
  have hx' : ∑ c ∈ S, w c • v c = x := by
    rw [Finset.sum_subset (Finset.subset_univ S)
      (show ∀ i ∈ Finset.univ, i ∉ S → w i • v i = 0 from
        fun c _ h => by rw [skip c h, zero_smul]), hx]
  rw [← hx']
  exact (convex_convexHull ℝ _).sum_mem (fun c _ => hw c) hs'
    (fun i hi => subset_convexHull _ _ ⟨i,hp i (Finset.mem_filter.mp hi).2,rfl⟩)

lemma Frame.halfspaces (H : Frame f v) : x ∈ body v ↔ ∀ s, 0 ≤ val (inward f s) x := by
  refine ⟨H.half, fun hx => ?_⟩
  obtain ⟨w,_,hw,hs,he⟩ := H.weights hx
  simpa [part,body] using combination_mem hw hs he (fun _ => True) (fun _ _ => trivial)

lemma Frame.exposed (H : Frame f v) (hx : x ∈ body v) (g : Form)
    (h : ∀ c, 0 ≤ val g (v c)) (hz : val g x = 0)
    (P : Corner → Prop) (hp : ∀ c, val g (v c) = 0 → P c) : x ∈ part v P := by
  obtain ⟨w,_,hw,hs,he⟩ := H.weights (H.half hx)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun c (_ : c ∈ Finset.univ) => mul_nonneg (hw c) (h c))).mp ((he g).trans hz)
  exact combination_mem hw hs he P fun c hn =>
    hp c ((mul_eq_zero.mp (h0 c (Finset.mem_univ c))).resolve_left hn)

end
end HexMesh
