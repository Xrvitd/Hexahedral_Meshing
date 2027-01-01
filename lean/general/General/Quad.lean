import Cone.Sides
import Cone.PyramidShape

/-!
A quadrilateral whose open diagonals meet, read from another corner or in the other direction.

`Crossed a b c d` says that the open diagonals `ac` and `bd` meet. Then the four points lie in one
plane and form a strictly convex quadrilateral. Every one of the eight ways to read the same
quadrilateral (start at any corner, in either direction) is crossed again, and the side from which
a point sees it changes by a known sign: `relabel`.
-/
namespace HexMesh.Cone.General
open Set
noncomputable section

/-- The open diagonals of the quadrilateral `a b c d` meet. -/
def Crossed (a b c d : Space) : Prop := (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty

lemma vol_first (a b d o : H) (i j k l : ℝ) :
    vol (i • a + j • b + k • d + l • o) b d o = i * vol a b d o := by
  simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma vol_second (a b d o : H) (i j k l : ℝ) :
    vol a (i • a + j • b + k • d + l • o) d o = j * vol a b d o := by
  simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma vol_third (a b d o : H) (i j k l : ℝ) :
    vol a b (i • a + j • b + k • d + l • o) o = k * vol a b d o := by
  simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma vol_fourth (a b d o : H) (i j k l : ℝ) :
    vol a b d (i • a + j • b + k • d + l • o) = l * vol a b d o := by
  simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma vol_none (b d o : H) : vol 0 b d o = 0 ∧ vol b 0 d o = 0 ∧ vol b d 0 o = 0 ∧
    vol b d o 0 = 0 := by
  simp only [vol,asRow,four,det3,Pi.zero_apply]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- Four homogeneous vectors with nonzero volume are independent. -/
lemma free_of_vol {a b d o : H} (nz : vol a b d o ≠ 0) (i j k l : ℝ)
    (e : i • a + j • b + k • d + l • o = 0) : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
  have h1 := vol_first a b d o i j k l
  have h2 := vol_second a b d o i j k l
  have h3 := vol_third a b d o i j k l
  have h4 := vol_fourth a b d o i j k l
  rw [e] at h1 h2 h3 h4
  rw [(vol_none b d o).1] at h1
  rw [(vol_none a d o).2.1] at h2
  rw [(vol_none a b o).2.2.1] at h3
  rw [(vol_none a b d).2.2.2] at h4
  exact ⟨(mul_eq_zero.mp h1.symm).resolve_right nz,(mul_eq_zero.mp h2.symm).resolve_right nz,
    (mul_eq_zero.mp h3.symm).resolve_right nz,(mul_eq_zero.mp h4.symm).resolve_right nz⟩

namespace Crossed
variable {a b c d : Space}

/-- The relation between the homogeneous corners. All four coefficients are positive. -/
lemma relation (h : Crossed a b c d) : ∃ u w r t : ℝ, 0 < u ∧ 0 < w ∧ 0 < r ∧ 0 < t ∧
    u • hom a + w • hom c = r • hom b + t • hom d := by
  obtain ⟨x,⟨u,w,hu,hw,uw,e1⟩,⟨r,t,hr,ht,rt,e2⟩⟩ := h
  refine ⟨u,w,r,t,hu,hw,hr,ht,?_⟩
  rw [← hom_blend _ _ _ _ uw,← hom_blend _ _ _ _ rt,e1,e2]

lemma turn (h : Crossed a b c d) : Crossed b c d a := by
  unfold Crossed at *
  rw [openSegment_symm ℝ c a,inter_comm]
  exact h

lemma mirror (h : Crossed a b c d) : Crossed b a d c := by
  unfold Crossed at *
  rw [inter_comm]
  exact h

/-- A pyramid over the quadrilateral. -/
lemma shape (h : Crossed a b c d) {o : Space} (nz : orient a b d o ≠ 0) :
    ∃ p : Shape, p.A = a ∧ p.B = b ∧ p.C = c ∧ p.D = d ∧ p.O = o := by
  obtain ⟨u,w,r,t,hu,hw,hr,ht,v⟩ := h.relation
  have e := congrArg (fun x : H => u⁻¹ • x) v
  dsimp only at e
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    inv_mul_cancel₀ hu.ne',one_smul] at e
  exact ⟨⟨⟨a,b,d,o,free_of_vol nz⟩,c,u⁻¹*r,u⁻¹*w,u⁻¹*t,mul_pos (inv_pos.mpr hu) hr,
    mul_pos (inv_pos.mpr hu) hw,mul_pos (inv_pos.mpr hu) ht,e⟩,rfl,rfl,rfl,rfl,rfl⟩

private lemma third {u w r t : ℝ} (hw : 0 < w)
    (v : u • hom a + w • hom c = r • hom b + t • hom d) :
    hom c = (-u/w) • hom a + (r/w) • hom b + (t/w) • hom d + (0:ℝ) • hom a := by
  have e : w • hom c = r • hom b + t • hom d - u • hom a := eq_sub_of_add_eq' v
  have s : hom c = w⁻¹ • (w • hom c) := by rw [smul_smul,inv_mul_cancel₀ hw.ne',one_smul]
  rw [s,e,smul_sub,smul_add,smul_smul,smul_smul,smul_smul,zero_smul,add_zero]
  rw [show -u/w = -(w⁻¹*u) by ring,show r/w = w⁻¹*r by ring,show t/w = w⁻¹*t by ring,neg_smul]
  abel

/-- Seen from any point, the quadrilateral read from the next corner has the same side. -/
lemma sgn_turn (h : Crossed a b c d) (x : Space) :
    sgn (orient b c a x) = sgn (orient a b d x) := by
  obtain ⟨u,w,r,t,hu,hw,hr,ht,v⟩ := h.relation
  have e : orient b c a x = (t/w) * orient a b d x := by
    unfold orient
    rw [third hw v]
    simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,sgn_mul,sgn_pos (div_pos ht hw),one_mul]

/-- Read in the other direction, it has the other side. -/
lemma sgn_mirror (h : Crossed a b c d) (x : Space) :
    sgn (orient b a c x) = -sgn (orient a b d x) := by
  obtain ⟨u,w,r,t,hu,hw,hr,ht,v⟩ := h.relation
  have e : orient b a c x = -((t/w) * orient a b d x) := by
    unfold orient
    rw [third hw v]
    simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,sgn_minus,sgn_mul,sgn_pos (div_pos ht hw),one_mul]
end Crossed

/-- The sign of a direction. -/
def sg : Bool → ℤ
  | true => 1
  | false => -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl
lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> rfl

/-- The corners `A B C D` of a quadrilateral read from the corner `k`, forward or backward. -/
def idx : Bool → Fin 4 → Fin 4 → Fin 4
  | true, k => ![k,k+1,k+2,k+3]
  | false, k => ![k+1,k,k+3,k+2]

/-- All eight readings of a crossed quadrilateral are crossed, have the same corners, and are seen
from the same side up to the sign of the direction. -/
theorem relabel (c : Fin 4 → Space) (h : Crossed (c 0) (c 1) (c 2) (c 3)) (fw : Bool)
    (k : Fin 4) :
    Crossed (c (idx fw k 0)) (c (idx fw k 1)) (c (idx fw k 2)) (c (idx fw k 3)) ∧
    ({c (idx fw k 0),c (idx fw k 1),c (idx fw k 2),c (idx fw k 3)} : Set Space) =
      {c 0,c 1,c 2,c 3} ∧
    ∀ x, sgn (orient (c (idx fw k 0)) (c (idx fw k 1)) (c (idx fw k 3)) x) =
      sg fw * sgn (orient (c 0) (c 1) (c 3) x) := by
  have s1 (x : Space) := h.sgn_turn x
  have s2 (x : Space) := h.turn.sgn_turn x
  have s3 (x : Space) := h.turn.turn.sgn_turn x
  have set (p q r s : Space) (e : ({p,q,r,s} : Set Space) = {c 0,c 1,c 2,c 3}) :
      ({q,p,s,r} : Set Space) = {c 0,c 1,c 2,c 3} := by
    rw [← e]
    ext y
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  -- Forward from every corner.
  have forward : ∀ k : Fin 4,
      Crossed (c k) (c (k+1)) (c (k+2)) (c (k+3)) ∧
      ({c k,c (k+1),c (k+2),c (k+3)} : Set Space) = {c 0,c 1,c 2,c 3} ∧
      ∀ x, sgn (orient (c k) (c (k+1)) (c (k+3)) x) = sgn (orient (c 0) (c 1) (c 3) x) := by
    intro k
    fin_cases k
    · exact ⟨h,rfl,fun _ => rfl⟩
    · refine ⟨h.turn,?_,fun x => s1 x⟩
      ext y
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    · refine ⟨h.turn.turn,?_,fun x => (s2 x).trans (s1 x)⟩
      ext y
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    · refine ⟨h.turn.turn.turn,?_,fun x => ((s3 x).trans (s2 x)).trans (s1 x)⟩
      ext y
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
  obtain ⟨f1,f2,f3⟩ := forward k
  cases fw
  · refine ⟨f1.mirror,set _ _ _ _ f2,fun x => ?_⟩
    change sgn (orient (c (k+1)) (c k) (c (k+2)) x) = -1 * sgn (orient (c 0) (c 1) (c 3) x)
    rw [f1.sgn_mirror x,f3 x,neg_one_mul]
  · exact ⟨f1,f2,fun x => (f3 x).trans (one_mul _).symm⟩
end
end HexMesh.Cone.General

#print axioms HexMesh.Cone.General.Crossed.shape
#print axioms HexMesh.Cone.General.relabel
