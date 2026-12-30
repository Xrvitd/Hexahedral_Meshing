import Cone.Meaning

namespace HexMesh.Cone
noncomputable section
open Proj

/-- A homogeneous basis, ordered A B D O in the reference pyramid. -/
structure Axes where
  a : H
  b : H
  d : H
  o : H

namespace Axes
variable (p : Axes)
def c := p.b + p.d - p.a
def det := vol p.a p.b p.d p.o
def turn := sgn p.det
def total := p.a+p.b+p.o
def toMap : H →ₗ[ℝ] H where
  toFun x := (x 3-x 0-x 1-x 2) • p.a + x 0 • p.b + x 1 • p.d + x 2 • p.o
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' := by
    intro r x
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
lemma formula (x : H) : p.toMap x = (x 3-x 0-x 1-x 2) • p.a +
    x 0 • p.b + x 1 • p.d + x 2 • p.o := rfl
@[simp] lemma pointA : p.toMap (hom a0) = p.a := by simp [formula,hom,a0]
@[simp] lemma pointB : p.toMap (hom b0) = p.b := by simp [formula,hom,b0]
@[simp] lemma pointD : p.toMap (hom d0) = p.d := by simp [formula,hom,d0]
@[simp] lemma pointO : p.toMap (hom o0) = p.o := by simp [formula,hom,o0]
@[simp] lemma pointC : p.toMap (hom c0) = p.c := by
  simp [formula,hom,c0,c]; abel

lemma determinant : LinearMap.det p.toMap = p.det := by
  have h := vol_linear p.toMap (hom a0) (hom b0) (hom d0) (hom o0)
  have e : vol (hom a0) (hom b0) (hom d0) (hom o0) = 1 := by
    norm_num [vol_hom,diffPt,det3,a0,b0,d0,o0]
  rw [pointA,pointB,pointD,pointO,e,mul_one] at h
  exact h.symm

variable {p}
def chart (h : p.det ≠ 0) : Chart := LinearMap.equivOfDetNeZero p.toMap (p.determinant.symm ▸ h)
lemma apply_chart (h : p.det ≠ 0) (v : H) : chart h v = p.toMap v := rfl
@[simp] lemma spin (h : p.det ≠ 0) : chirality (chart h) = p.turn := by
  change sgn (LinearMap.det p.toMap) = _
  rw [determinant]; rfl

structure Solid (p : Axes) : Prop where
  nz : p.det ≠ 0
  a : 0 < p.a 3
  b : 0 < p.b 3
  c : 0 < p.c 3
  d : 0 < p.d 3
  o : 0 < p.o 3

lemma Solid.safe (h : p.Solid) : squareCone ⊆ good (chart h.nz) := by
  rw [square_hull]
  refine convexHull_min ?_ (Proj.region _)
  intro x hx
  change 0 < p.toMap (hom x) 3
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · rw [pointA]; exact h.a
  · rw [pointB]; exact h.b
  · rw [pointC]; exact h.c
  · rw [pointD]; exact h.d
  · rw [pointO]; exact h.o
end Axes

namespace Table
def standard (v : R) : Prop :=
  weak v.x = true ∧ weak v.y = true ∧ weak v.z = true ∧
  weak (minus (minus v.w v.x) v.z) = true ∧ weak (minus (minus v.w v.y) v.z) = true

instance (v : R) : Decidable (standard v) := by unfold standard; infer_instance

def banded (v : R) : Prop :=
  let a := minus (minus v.w v.x) v.z
  let m := Pattern.m
  weak a = true ∧ weak v.x = true ∧ weak v.z = true ∧
  weak (minus a v.y) = true ∧ weak (minus v.x v.y) = true ∧ weak (minus v.z v.y) = true ∧
  weak (combine (times m a) v.y) = true ∧ weak (combine (times m v.x) v.y) = true ∧
  weak (combine (times m v.z) v.y) = true

instance (v : R) : Decidable (banded v) := by unfold banded; dsimp only; infer_instance

variable {d : Table} {p : Axes} (u : Args)
lemma safe_standard (h : d.Valid) (ok : ∀ i : d.Id, ∀ c : Corner, standard (d.v i c))
    (good : p.Solid) : d.Safe u (Axes.chart good.nz) := by
  intro i c
  have hw := u.positive ((h.1 i).1 c).1
  obtain ⟨a,b,f,g,k⟩ := ok i c
  have hx := u.nonneg a
  have hy := u.nonneg b
  have hz := u.nonneg f
  have ux := u.nonneg g
  have uy := u.nonneg k
  simp only [Args.eval_minus] at ux uy
  apply good.safe
  change u.point (d.v i c) ∈ squareCone
  simp only [squareCone,Set.mem_setOf_eq,Args.point,Matrix.cons_val_zero,Matrix.cons_val_one,third]
  exact ⟨div_nonneg hx hw.le,div_nonneg hy hw.le,div_nonneg hz hw.le,
    by rw [← add_div,div_le_iff₀ hw]; linarith,
    by rw [← add_div,div_le_iff₀ hw]; linarith⟩

private lemma axial {a b o n x y z w m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ho : 0 < o) (hl : 0 < a+b+o+n)
    (hr : 0 < a+b+o-m*n) (hw : 0 < w)
    (h1 : 0 ≤ w-x-z) (h2 : 0 ≤ x) (h3 : 0 ≤ z)
    (h4 : 0 ≤ w-x-z-y) (h5 : 0 ≤ x-y) (h6 : 0 ≤ z-y)
    (h7 : 0 ≤ m*(w-x-z)+y) (h8 : 0 ≤ m*x+y) (h9 : 0 ≤ m*z+y) (hm : 0 < m) :
    0 < (w-x-y-z)*a+x*b+y*(a+n)+z*o := by
  rcases lt_trichotomy y 0 with h|h|h
  · apply pos_of_mul_pos_right _ hm.le
    linarith only [mul_pos (neg_pos.mpr h) hr, mul_nonneg h7 ha.le,
      mul_nonneg h8 hb.le,mul_nonneg h9 ho.le]
  · subst y
    have t : 0 < w-x-z ∨ 0 < x ∨ 0 < z := by by_contra! e; linarith
    simp only [sub_zero,zero_mul,add_zero]
    rcases t with t|t|t
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos t ha)
        (mul_nonneg h2 hb.le)) (mul_nonneg h3 ho.le)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg h1 ha.le)
        (mul_pos t hb)) (mul_nonneg h3 ho.le)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h1 ha.le)
        (mul_nonneg h2 hb.le)) (mul_pos t ho)
  · linarith only [mul_pos h hl, mul_nonneg h4 ha.le,mul_nonneg h5 hb.le,mul_nonneg h6 ho.le]

lemma safe_band {a b o N : H} (h : d.Valid)
    (ok : ∀ i : d.Id, ∀ c : Corner, banded (d.v i c))
    (nz : (Axes.mk a b (a+N) o).det ≠ 0)
    (ha : 0 < a 3) (hb : 0 < b 3) (ho : 0 < o 3)
    (hl : 0 < a 3+b 3+o 3+N 3) (hr : 0 < a 3+b 3+o 3-u.m.val*N 3) :
    d.Safe u (Axes.chart nz) := by
  intro i c
  let v := d.v i c
  have hw : 0 < u.eval v.w := u.positive ((h.1 i).1 c).1
  have hv : u.point v = dropH (u.vec v) := by funext i; fin_cases i <;> rfl
  change 0 < Axes.chart nz (hom (u.point v)) 3
  rw [hv,hom_drop (show 0 < u.vec v 3 from hw),map_smul,Axes.apply_chart,Axes.formula]
  simp only [Pi.smul_apply,smul_eq_mul, Pi.add_apply]
  apply mul_pos (inv_pos.mpr hw)
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := ok i c
  replace e1 := u.nonneg e1; replace e2 := u.nonneg e2; replace e3 := u.nonneg e3
  replace e4 := u.nonneg e4; replace e5 := u.nonneg e5; replace e6 := u.nonneg e6
  replace e7 := u.nonneg e7; replace e8 := u.nonneg e8; replace e9 := u.nonneg e9
  simp only [Args.eval_minus,Args.eval_times,Args.eval_combine,Pattern.m,Args.one_code,Args.factor_11]
    at e1 e4 e5 e6 e7 e8 e9
  exact axial ha hb ho hl hr hw e1 e2 e3 e4 e5 e6 e7 e8 e9 u.m.pos
end Table
end
end HexMesh.Cone
