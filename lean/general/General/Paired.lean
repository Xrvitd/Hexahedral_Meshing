import General.FreePair
import General.Visible
import Cone.Boundary
import Cone.PhysicalMap

/-!
Any number of quadrilateral faces.

`2n` pyramids with one apex, in `n` pairs. All weights are 1. Every pair is filled on its own by
`Sheet.free`, so no equation between the faces is solved. The radial triangles that are not inside
a pair carry a fixed patch of four quadrilaterals. `Pairing.flip` says that these patches cancel in
pairs. Then the 385 n cells realize the oriented quadrilaterals. They form a face-to-face mesh of a convex
solid (`mesh`) and of a solid that is only star-shaped (`meshView`). Faces in one plane are
allowed.
-/
namespace HexMesh.Cone.General
open Set Trilinear
noncomputable section

lemma realizes_sum {c : ℕ} : ∀ (n : ℕ) (g : Fin n → Test → ℤ), (∀ k, Realizes c (g k)) →
    Realizes (c*n) (fun e => ∑ k, g k e)
  | 0, _, _ => ⟨fun i => i.elim0,fun e => by simp⟩
  | n+1, g, h => by
    have r := (realizes_sum n (fun k => g k.castSucc) (fun k => h _)).add (h (Fin.last n))
    rw [Nat.mul_add_one]
    apply r.pointwise
    intro e
    rw [Fin.sum_univ_castSucc]

/-- Unit weights at the four base corners. -/
def unitSheet (s : Shape) : Shell.Sheet := ⟨s,.unit,.unit,.unit,.unit⟩
/-- The side of the plane ABD on which the apex lies. -/
def sign (s : Shape) : ℤ := sgn (orient s.A s.B s.D s.O)
def quad (s : Shape) : Set Space := convexHull ℝ ({s.A,s.B,s.C,s.D} : Set Space)
/-- The three radial triangles with a patch are CBO, CDO and ADO. A and C are the red corners. -/
def redAt (s : Shape) : Fin 3 → Space := ![s.C,s.C,s.A]
def blueAt (s : Shape) : Fin 3 → Space := ![s.B,s.D,s.D]
def sideSign (s : Shape) : Fin 3 → ℤ := ![sign s,-sign s,sign s]

lemma unit_boundary (s : Shape) (e : Test) :
    sign s * (unitSheet s).boundary e = sign s * e.quad s.A s.B s.C s.D +
      ∑ j : Fin 3, sideSign s j * e.tri (hom (redAt s j)) (hom (blueAt s j)) (hom s.O) := by
  simp only [Shell.Sheet.boundary,unitSheet,Scale.unit,one_smul,Fin.sum_univ_three,redAt,blueAt,
    sideSign,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The combinatorial input. The two pyramids of pair `k` are `s (k,true)` and `s (k,false)`.
They share the corners A and B and lie on opposite sides of the plane ABO. The map `flip` pairs
the other radial triangles: the same red corner, the same blue corner, opposite sides. -/
structure Pairing (n : ℕ) (s : Fin n × Bool → Shape) (o : Space) where
  nz : ∀ i, orient (s i).A (s i).B (s i).D (s i).O ≠ 0
  apex : ∀ i, (s i).O = o
  a : ∀ k, (s (k,true)).A = (s (k,false)).A
  b : ∀ k, (s (k,true)).B = (s (k,false)).B
  opposite : ∀ k, sign (s (k,false)) = -sign (s (k,true))
  flip : (Fin n × Bool) × Fin 3 → (Fin n × Bool) × Fin 3
  back : Function.Involutive flip
  sameRed : ∀ t, redAt (s (flip t).1) (flip t).2 = redAt (s t.1) t.2
  sameBlue : ∀ t, blueAt (s (flip t).1) (flip t).2 = blueAt (s t.1) t.2
  otherSide : ∀ t, sideSign (s (flip t).1) (flip t).2 = -sideSign (s t.1) t.2

namespace Pairing
variable {n : ℕ} {s : Fin n × Bool → Shape} {o : Space}

/-- 385 cells for every pair realize the oriented faces. No solid is mentioned yet. -/
theorem realizes (h : Pairing n s o) :
    Realizes (385*n) (fun e => ∑ i, sign (s i) * e.quad (s i).A (s i).B (s i).C (s i).D) := by
  have pair (k : Fin n) : Realizes 385 (fun e =>
      sign (s (k,true)) * (unitSheet (s (k,true))).boundary e +
      sign (s (k,false)) * (unitSheet (s (k,false))).boundary e) :=
    Shell.Sheet.free (unitSheet (s (k,true))) (unitSheet (s (k,false))) (h.nz _) (h.nz _)
      (h.a k) (h.b k) ((h.apex _).trans (h.apex _).symm) rfl rfl (h.opposite k)
  apply (realizes_sum n _ pair).pointwise
  intro e
  let f : (Fin n × Bool) × Fin 3 → ℤ := fun t =>
    sideSign (s t.1) t.2 * e.tri (hom (redAt (s t.1) t.2)) (hom (blueAt (s t.1) t.2)) (hom o)
  have anti (t : (Fin n × Bool) × Fin 3) : f (h.flip t) = -f t := by
    simp only [f,h.sameRed,h.sameBlue,h.otherSide,neg_mul]
  have same : ∑ t, f (h.flip t) = ∑ t, f t := Equiv.sum_comp h.back.toPerm f
  have minus : ∑ t, f (h.flip t) = -∑ t, f t := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun t _ => anti t)
  have zero : ∑ t, f t = 0 := by linarith
  have each (i : Fin n × Bool) : sign (s i) * (unitSheet (s i)).boundary e =
      sign (s i) * e.quad (s i).A (s i).B (s i).C (s i).D + ∑ j : Fin 3, f (i,j) := by
    rw [unit_boundary,h.apex]
  calc ∑ k : Fin n, (sign (s (k,true)) * (unitSheet (s (k,true))).boundary e +
          sign (s (k,false)) * (unitSheet (s (k,false))).boundary e)
      = ∑ i : Fin n × Bool, sign (s i) * (unitSheet (s i)).boundary e := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
    _ = ∑ i : Fin n × Bool, sign (s i) * e.quad (s i).A (s i).B (s i).C (s i).D +
          ∑ t, f t := by
        rw [Fintype.sum_prod_type (f := f),← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => each i)
    _ = _ := by rw [zero,add_zero]

/-- A solid whose boundary is the union of the faces. The faces may lie in one plane. `close`
turns a trace into a mesh: it is `mesh_of_trace` on a convex solid and `mesh_of_view` on a
star-shaped solid. The cells are kept with their wall planes (`Atlas`), which `General.glue`
needs. -/
theorem closes {K : Set Space} (h : Pairing n s o) (i0 : Fin n × Bool)
    (close : ∀ a : Atlas (Fin (385*n)), Trace a K → Mesh a.v K)
    (skin : frontier K = ⋃ i, quad (s i))
    (extreme : ∀ i j, i ≠ j → IsExtreme ℝ (quad (s i)) (quad (s i) ∩ quad (s j)))
    (proper : ∀ i j, i ≠ j → ∃ x ∈ quad (s i), x ∉ quad (s j)) :
    ∃ a : Atlas (Fin (385*n)), Mesh a.v K ∧
      (∀ i, ∃ j w, wallQuad (a.v j) w = quad (s i)) ∧
      (∀ j c, a.v j c ∈ frontier K →
        ∃ i, a.v j c ∈ ({(s i).A,(s i).B,(s i).C,(s i).D} : Set Space)) := by
  obtain ⟨a,eq⟩ := h.realizes.proof
  let b : Envelope a K (fun i => quad (s i)) :=
    { skin := skin
      closed := fun i => (Set.toFinite _).isClosed_convexHull
      convex := fun _ => convex_convexHull _ _
      extreme := extreme
      proper := proper
      filled := fun i => ⟨(s i).A,subset_convexHull ℝ _ (by simp)⟩
      charge := fun x i => sign (s i) * sgn (orient (s i).A (s i).B (s i).D x)
      unit := by
        intro x i
        unfold sign
        rw [← sgn_mul]
        unfold sgn; split_ifs <;> decide
      seen := fun i => ⟨(s i).O,mul_ne_zero (sgn_ne (h.nz i)) (sgn_ne (h.nz i))⟩
      balance := by
        intro z
        rw [eq]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Test.quad,quad,orient]
        ring }
  have m := close a (b.trace i0)
  refine ⟨a,m,b.full,?_⟩
  intro j c hc
  rw [skin,mem_iUnion] at hc
  obtain ⟨i,hi⟩ := hc
  obtain ⟨k,w,e⟩ := b.full i
  exact ⟨i,m.no_split (S := {(s i).A,(s i).B,(s i).C,(s i).D}) e j c hi⟩

/-- A convex solid whose boundary is the union of the faces, with the wall planes of the cells. -/
theorem framed {K : Set Space} (h : Pairing n s o) (i0 : Fin n × Bool)
    (hk : IsCompact K) (cv : Convex ℝ K) (ho : o ∈ K)
    (skin : frontier K = ⋃ i, quad (s i))
    (extreme : ∀ i j, i ≠ j → IsExtreme ℝ (quad (s i)) (quad (s i) ∩ quad (s j)))
    (proper : ∀ i j, i ≠ j → ∃ x ∈ quad (s i), x ∉ quad (s j)) :
    ∃ a : Atlas (Fin (385*n)), Mesh a.v K ∧
      (∀ i, ∃ j w, wallQuad (a.v j) w = quad (s i)) ∧
      (∀ j c, a.v j c ∈ frontier K →
        ∃ i, a.v j c ∈ ({(s i).A,(s i).B,(s i).C,(s i).D} : Set Space)) :=
  h.closes i0 (fun _ t => mesh_of_trace t hk.isClosed cv ho) skin extreme proper

/-- A star-shaped solid whose boundary is the union of the faces, with the wall planes of the
cells. The solid is seen from the common apex (`View`) and need not be convex. -/
theorem framedView {K : Set Space} (h : Pairing n s o) (i0 : Fin n × Bool) (v : View K o)
    (skin : frontier K = ⋃ i, quad (s i))
    (extreme : ∀ i j, i ≠ j → IsExtreme ℝ (quad (s i)) (quad (s i) ∩ quad (s j)))
    (proper : ∀ i j, i ≠ j → ∃ x ∈ quad (s i), x ∉ quad (s j)) :
    ∃ a : Atlas (Fin (385*n)), Mesh a.v K ∧
      (∀ i, ∃ j w, wallQuad (a.v j) w = quad (s i)) ∧
      (∀ j c, a.v j c ∈ frontier K →
        ∃ i, a.v j c ∈ ({(s i).A,(s i).B,(s i).C,(s i).D} : Set Space)) :=
  h.closes i0 (fun _ t => mesh_of_view t v) skin extreme proper

/-- A convex solid whose boundary is the union of the faces. The faces may lie in one plane.
The mesh has 385 n cells, every face is one whole cell face, no mesh vertex on the boundary is
new, and every trilinear cell map is a homeomorphism with a determinant of one sign. -/
theorem mesh {K : Set Space} (h : Pairing n s o) (i0 : Fin n × Bool)
    (hk : IsCompact K) (cv : Convex ℝ K) (ho : o ∈ K)
    (skin : frontier K = ⋃ i, quad (s i))
    (extreme : ∀ i j, i ≠ j → IsExtreme ℝ (quad (s i)) (quad (s i) ∩ quad (s j)))
    (proper : ∀ i j, i ≠ j → ∃ x ∈ quad (s i), x ∉ quad (s j)) :
    ∃ t : Fin (385*n) → Corner → Space, Mesh t K ∧
      (∀ i, ∃ j w, wallQuad (t j) w = quad (s i)) ∧
      (∀ j c, t j c ∈ frontier K →
        ∃ i, t j c ∈ ({(s i).A,(s i).B,(s i).C,(s i).D} : Set Space)) ∧
      (∀ j, RegularQ1 (t j) ∧ HomeomorphicQ1 (t j)) := by
  obtain ⟨a,m,full,old⟩ := h.framed i0 hk cv ho skin extreme proper
  exact ⟨a.v,m,full,old,fun j => ⟨signed (a.frame j),physical (a.frame j)⟩⟩

/-- The same for a star-shaped solid, which need not be convex: the solid is compact, the common
apex is an interior point, and the segment from the apex to a boundary point meets the boundary
only at its end (`View`). -/
theorem meshView {K : Set Space} (h : Pairing n s o) (i0 : Fin n × Bool) (v : View K o)
    (skin : frontier K = ⋃ i, quad (s i))
    (extreme : ∀ i j, i ≠ j → IsExtreme ℝ (quad (s i)) (quad (s i) ∩ quad (s j)))
    (proper : ∀ i j, i ≠ j → ∃ x ∈ quad (s i), x ∉ quad (s j)) :
    ∃ t : Fin (385*n) → Corner → Space, Mesh t K ∧
      (∀ i, ∃ j w, wallQuad (t j) w = quad (s i)) ∧
      (∀ j c, t j c ∈ frontier K →
        ∃ i, t j c ∈ ({(s i).A,(s i).B,(s i).C,(s i).D} : Set Space)) ∧
      (∀ j, RegularQ1 (t j) ∧ HomeomorphicQ1 (t j)) := by
  obtain ⟨a,m,full,old⟩ := h.framedView i0 v skin extreme proper
  exact ⟨a.v,m,full,old,fun j => ⟨signed (a.frame j),physical (a.frame j)⟩⟩
end Pairing
end
end HexMesh.Cone.General

#print axioms HexMesh.Cone.General.Pairing.realizes
#print axioms HexMesh.Cone.General.Pairing.framed
#print axioms HexMesh.Cone.General.Pairing.mesh
#print axioms HexMesh.Cone.General.Pairing.meshView
