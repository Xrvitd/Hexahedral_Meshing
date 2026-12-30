import Cone.MeshChange

/-!
The two collars are parametrized as in review/moving.py.  Pulling each
displaced cap back through the common chart leaves points on the old
corner-to-waist lines.  Positive rescaling of the pulled cap equations is
an exact degree of freedom: the complete core moves by a single chart.

This file works over the real numbers.  The conditions on the two charts,
the original mesh, and the affine denominators are explicit hypotheses.
-/
namespace HexMesh.Cone.Relayer
noncomputable section
open Set Proj

abbrev Covector := H →ₗ[ℝ] ℝ

/-- The combined homogeneous displacement before pulling individual caps. -/
def update (n g : Covector) (L P V : H) : H :=
  V + n V • L + g V • P

/-- Pull back a cap corner.  The harmless factor 1 / u X is omitted. -/
def pulled (u n : Covector) (A X : H) : H :=
  (u X + n X) • A - n A • X

def replaceForm (u n : Covector) (c : ℝ) : Covector := c • (u + n) - u

theorem on_new_cap (u n : Covector) (A X : H) (ha : u A = 0) :
    (u + n) (pulled u n A X) = 0 := by
  simp [pulled, ha]
  ring

theorem pull_scale (u n : Covector) (A X : H) (ha : u A = 0) (c : ℝ) :
    pulled u (replaceForm u n c) A X = c • pulled u n A X := by
  funext i
  simp [pulled, replaceForm, ha]
  ring

/-- In a waist frame u X = 1 this is the cap step
    (1 + n X) A - n A X + n A L of the original layer formula. -/
theorem moved_corner (u n : Covector) (A X L : H) :
    pulled u n A X + n (pulled u n A X) • L =
    (u X + n X) • A - n A • X + (u X * n A) • L := by
  have eq : n (pulled u n A X) = u X * n A := by
    simp [pulled]
    ring
  rw [eq]
  rfl

/-- The second step uses the covector pulled through the inverse first
    chart. Its expression on the original frame is the rank-two update. -/
theorem two_steps (A : Chart) (n g : Covector) (L P : H)
    (hA : ∀ V, A V = V + n V • L) (V : H) :
    A V + g (A.symm (A V)) • P = update n g L P V := by
  rw [A.symm_apply_apply, hA V]
  rfl

/-- Outer vertices stay fixed. Only the two cap equations need to vanish. -/
structure Boundary where
  U : Covector
  D : Covector
  A : Fin 4 → H
  X : Fin 4 → H
  B : Fin 4 → H
  top : ∀ i, U (A i) = 0
  bottom : ∀ i, D (B i) = 0

inductive Ring where
  | upper | waist | lower

abbrev Label := Ring × Fin 4

def pull (b : Boundary) (n g : Covector) : Label → H
  | (.upper, i) => pulled b.U n (b.A i) (b.X i)
  | (.waist, i) => b.X i
  | (.lower, i) => pulled b.D g (b.B i) (b.X i)

def scale (a d : ℝ) : Label → ℝ
  | (.upper, _) => a
  | (.waist, _) => 1
  | (.lower, _) => d

theorem pull_row (b : Boundary) (n g : Covector) (a d : ℝ) (i : Label) :
    pull b (replaceForm b.U n a) (replaceForm b.D g d) i =
      scale a d i • pull b n g i := by
  obtain ⟨s, j⟩ := i
  cases s with
  | upper => exact pull_scale _ _ _ _ (b.top j) a
  | waist => exact (one_smul ℝ (b.X j)).symm
  | lower => exact pull_scale _ _ _ _ (b.bottom j) d

theorem scale_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (i : Label) :
    0 < scale a d i := by
  obtain ⟨s,j⟩ := i
  cases s with
  | upper => exact ha
  | waist => exact zero_lt_one
  | lower => exact hd

/-- Equality on homogeneous lifts, so the normalization is independent
    of which of the two adjacent cell charts visits a shared corner. -/
theorem coherent (F G : Chart) (p q : H) (k : ℝ) (hk : 0 < k)
    (e : q = k • p) (hf : 0 < F p 3) (hg : 0 < G q 3) :
    dropH (F p) ∈ good (F.symm.trans G) ∧
    act (F.symm.trans G) (dropH (F p)) = dropH (G q) := by
  subst q
  rw [map_smul] at hg
  have hg' : 0 < G p 3 := pos_of_mul_pos_right (show 0 < k * G p 3 from hg) hk.le
  have eq : (F.symm.trans G) (hom (dropH (F p))) = (F p 3)⁻¹ • G p := by
    rw [hom_drop hf, map_smul]
    simp
  constructor
  · change 0 < (F.symm.trans G) (hom (dropH (F p))) 3
    rw [eq]
    exact mul_pos (inv_pos.mpr hf) hg'
  · unfold act
    rw [eq, drop_scale _ (inv_pos.mpr hf), map_smul, drop_scale _ hk]

def shape (V : Label → H) : Set Space :=
  convexHull ℝ (Set.range (fun i => dropH (V i)))

/-- Positive denominators need only be tested at the twelve input corners
    of the core. The whole convex hull and every cell then use one chart. -/
theorem carry_mesh {I : Type} {v : I → Corner → Space}
    (F G : Chart) (r s : Label → H)
    (same : ∀ i, ∃ k : ℝ, 0 < k ∧ s i = k • r i)
    (hf : ∀ i, 0 < F (r i) 3) (hg : ∀ i, 0 < G (s i) 3)
    (mesh : Mesh v (shape (fun i => F (r i)))) :
    Mesh (fun j c => act (F.symm.trans G) (v j c)) (shape (fun i => G (s i))) := by
  let Z := F.symm.trans G
  let a := fun i => dropH (F (r i))
  let b := fun i => dropH (G (s i))
  have h (i : Label) : a i ∈ good Z ∧ act Z (a i) = b i := by
    obtain ⟨k,hk,e⟩ := same i
    exact coherent F G _ _ k hk e (hf i) (hg i)
  have ok : range a ⊆ good Z := by
    rintro _ ⟨i,rfl⟩
    exact (h i).1
  have im : act Z '' range a = range b := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(h i).2.symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨a i,mem_range_self i,(h i).2⟩
  have result := mesh.transport Z (convexHull_min ok (region Z))
  change Mesh (fun j c => act Z (v j c)) (act Z '' convexHull ℝ (range a)) at result
  rw [image_hull Z ok, im] at result
  exact result

/-- Two genuinely different sets of pole vectors and cap scales are allowed.
    A chart is required for each combined update. This proves transport of
    the core; the new outside collar cells have their own geometric checks. -/
theorem relayer {I : Type} {v : I → Corner → Space}
    (b : Boundary) (n g : Covector) (L P L' P' : H)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (F G : Chart)
    (hF : ∀ V, F V = update n g L P V)
    (hG : ∀ V, G V = update (replaceForm b.U n a) (replaceForm b.D g d) L' P' V)
    (hf : ∀ i, 0 < update n g L P (pull b n g i) 3)
    (hg : ∀ i, 0 < update (replaceForm b.U n a) (replaceForm b.D g d) L' P'
      (pull b (replaceForm b.U n a) (replaceForm b.D g d) i) 3)
    (mesh : Mesh v (shape (fun i => update n g L P (pull b n g i)))) :
    Mesh (fun j c => act (F.symm.trans G) (v j c))
      (shape (fun i => update (replaceForm b.U n a) (replaceForm b.D g d) L' P'
        (pull b (replaceForm b.U n a) (replaceForm b.D g d) i))) := by
  have same (i : Label) : ∃ k : ℝ, 0 < k ∧
      pull b (replaceForm b.U n a) (replaceForm b.D g d) i = k • pull b n g i :=
    ⟨scale a d i,scale_pos ha hd i,pull_row b n g a d i⟩
  simp only [← hF] at hf mesh
  simp only [← hG] at hg ⊢
  exact carry_mesh F G _ _ same hf hg mesh

#print axioms on_new_cap
#print axioms pull_scale
#print axioms moved_corner
#print axioms two_steps
#print axioms pull_row
#print axioms coherent
#print axioms carry_mesh
#print axioms relayer

end
end HexMesh.Cone.Relayer
