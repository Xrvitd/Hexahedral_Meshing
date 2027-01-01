import General.Matching
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
An oriented closed surface of quadrilaterals with a two-colouring of its vertices.

The faces are given by their four corners in cyclic order. Every oriented side occurs once
(`once`) and its reverse occurs too (`twice`), so every edge lies in exactly two faces, which
traverse it in opposite directions. The corners of every face alternate between the two colours,
and the faces are connected through their sides.

`Surface.fourCut` shows that every nonempty proper set of faces is left by at least four sides.
The number of such sides is even at every vertex, so it is not two: two sides would have the same
ends, and an edge lies in only two faces, one of them inside the set and one outside. Together with
`Gluing.mate` this gives a matching of the faces in adjacent pairs when their number is even.

No geometry is used here.
-/
namespace HexMesh.Cone.General
open Finset
noncomputable section

/-- Faces of an oriented closed quadrangulated surface. A side is a pair `(f,k)`: it runs from the
corner `k` of the face `f` to the corner `k+1`. -/
structure Surface (V F : Type) where
  corner : F → Fin 4 → V
  red : V → Bool
  alternate : ∀ f k, red (corner f (k+1)) = !red (corner f k)
  once : ∀ d d' : F × Fin 4, corner d.1 d.2 = corner d'.1 d'.2 →
    corner d.1 (d.2+1) = corner d'.1 (d'.2+1) → d = d'
  twice : ∀ d : F × Fin 4, ∃ d' : F × Fin 4,
    corner d'.1 d'.2 = corner d.1 (d.2+1) ∧ corner d'.1 (d'.2+1) = corner d.1 d.2
  connected : ∀ S : Set F, S.Nonempty → S ≠ Set.univ → ∃ d d' : F × Fin 4, d.1 ∈ S ∧ d'.1 ∉ S ∧
    corner d'.1 d'.2 = corner d.1 (d.2+1) ∧ corner d'.1 (d'.2+1) = corner d.1 d.2

/-- The last field of `Surface` in a form that can be decided for a small list of faces. -/
lemma Surface.connected_of_bool {V F : Type} {corner : F → Fin 4 → V}
    (h : ∀ b : F → Bool, (∃ f, b f = true) → (∃ f, b f = false) → ∃ d d' : F × Fin 4,
      b d.1 = true ∧ b d'.1 = false ∧
      corner d'.1 d'.2 = corner d.1 (d.2+1) ∧ corner d'.1 (d'.2+1) = corner d.1 d.2)
    (S : Set F) (ne : S.Nonempty) (proper : S ≠ Set.univ) : ∃ d d' : F × Fin 4,
      d.1 ∈ S ∧ d'.1 ∉ S ∧
      corner d'.1 d'.2 = corner d.1 (d.2+1) ∧ corner d'.1 (d'.2+1) = corner d.1 d.2 := by
  classical
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ : ∃ y, y ∉ S := by
    by_contra no
    exact proper (Set.eq_univ_of_forall (fun y => by_contra (fun hy => no ⟨y,hy⟩)))
  obtain ⟨d,d',h1,h2,h3,h4⟩ := h (fun f => decide (f ∈ S)) ⟨x,decide_eq_true hx⟩
    ⟨y,decide_eq_false hy⟩
  exact ⟨d,d',of_decide_eq_true h1,of_decide_eq_false h2,h3,h4⟩

namespace Surface
variable {V F : Type} (q : Surface V F)

def tail (d : F × Fin 4) : V := q.corner d.1 d.2
def head (d : F × Fin 4) : V := q.corner d.1 (d.2+1)

lemma head_red (d : F × Fin 4) : q.red (q.head d) = !q.red (q.tail d) := q.alternate d.1 d.2

lemma ends_ne (d : F × Fin 4) : q.tail d ≠ q.head d := by
  intro e
  have h := q.head_red d
  rw [← e] at h
  cases hr : q.red (q.tail d) <;> simp [hr] at h

/-- The same edge in the other face. -/
def across (d : F × Fin 4) : F × Fin 4 := Classical.choose (q.twice d)
lemma across_tail (d : F × Fin 4) : q.tail (q.across d) = q.head d :=
  (Classical.choose_spec (q.twice d)).1
lemma across_head (d : F × Fin 4) : q.head (q.across d) = q.tail d :=
  (Classical.choose_spec (q.twice d)).2

lemma across_unique {d d' : F × Fin 4} (t : q.tail d' = q.head d) (h : q.head d' = q.tail d) :
    d' = q.across d :=
  q.once _ _ (t.trans (q.across_tail d).symm) (h.trans (q.across_head d).symm)

lemma across_across (d : F × Fin 4) : q.across (q.across d) = d :=
  (q.across_unique (q.across_head d).symm (q.across_tail d).symm).symm

lemma across_ne (d : F × Fin 4) : q.across d ≠ d := by
  intro e
  have h := q.across_tail d
  rw [e] at h
  exact q.ends_ne d h

def gluing : Gluing F := ⟨q.across,q.across_across⟩

private lemma one_one : (1 : ZMod 2) + 1 = 0 := by decide

variable [Fintype F]

/-- A function on the sides that takes the same value on both sides of every edge has sum zero
modulo two. -/
private lemma paired (φ : F × Fin 4 → ZMod 2) (h : ∀ d, φ (q.across d) = φ d) :
    ∑ d, φ d = 0 :=
  Finset.sum_ninvolution q.across (fun d => by rw [h,CharTwo.add_self_eq_zero])
    (fun d _ => q.across_ne d) (fun d => Finset.mem_univ _) q.across_across

theorem fourCut : q.gluing.FourCut := by
  classical
  intro S ne proper
  let L : Finset (F × Fin 4) := univ.filter (fun d => d.1 ∈ S ∧ (q.across d).1 ∉ S)
  have eL : q.gluing.leaving S = ↑L := by
    ext d
    simp only [L,Gluing.leaving,gluing,Set.mem_setOf_eq,Finset.coe_filter,Finset.mem_univ,true_and]
  rw [eL,Set.ncard_coe_finset]
  have inL (d : F × Fin 4) : d ∈ L ↔ d.1 ∈ S ∧ (q.across d).1 ∉ S := by
    simp only [L,Finset.mem_filter,Finset.mem_univ,true_and]
  let s : F × Fin 4 → ZMod 2 := fun d => if d.1 ∈ S then 1 else 0
  have ind (d : F × Fin 4) :
      (if d.1 ∈ S ∧ (q.across d).1 ∉ S then (1 : ZMod 2) else 0) =
        s d + s d * s (q.across d) := by
    by_cases h1 : d.1 ∈ S <;> by_cases h2 : (q.across d).1 ∈ S <;> simp [s,h1,h2,one_one]
  -- The number of sides that leave `S` is even.
  have even : Even L.card := by
    rw [← ZMod.natCast_eq_zero_iff_even,Finset.card_eq_sum_ones,Nat.cast_sum]
    simp only [Nat.cast_one,L,Finset.sum_filter,ind,Finset.sum_add_distrib]
    have h1 : ∑ d, s d = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro f _
      change ∑ _k : Fin 4, (if f ∈ S then (1 : ZMod 2) else 0) = 0
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      split
      · decide
      · exact smul_zero 4
    have h2 : ∑ d, s d * s (q.across d) = 0 :=
      q.paired _ (fun d => by rw [q.across_across,mul_comm])
    rw [h1,h2,add_zero]
  -- At every vertex the number of ends of such sides is even.
  have vertex (v : V) : ∑ d ∈ L, ((if q.tail d = v then (1 : ZMod 2) else 0) +
      (if q.head d = v then 1 else 0)) = 0 := by
    let t : F × Fin 4 → ZMod 2 := fun d => if q.tail d = v then 1 else 0
    let h : F × Fin 4 → ZMod 2 := fun d => if q.head d = v then 1 else 0
    change ∑ d ∈ L, (t d + h d) = 0
    have split : ∑ d ∈ L, (t d + h d) =
        (∑ d, s d * t d + ∑ d, s d * h d) + ∑ d, s d * s (q.across d) * (t d + h d) := by
      simp only [L,Finset.sum_filter]
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      rw [← mul_add,← add_mul,← ind d,ite_mul,one_mul,zero_mul]
    let ρ : F × Fin 4 ≃ F × Fin 4 := (Equiv.refl F).prodCongr (Equiv.addRight 1)
    have turn : ∑ d, s d * h d = ∑ d, s d * t d := by
      rw [← Equiv.sum_comp ρ (fun d => s d * t d)]
      rfl
    have pair : ∑ d, s d * s (q.across d) * (t d + h d) = 0 := by
      apply q.paired
      intro d
      simp only [t,h,q.across_across,q.across_tail,q.across_head]
      ring
    rw [split,turn,pair,CharTwo.add_self_eq_zero,add_zero]
  -- Some side leaves `S`, because the faces are connected.
  have some : 0 < L.card := by
    obtain ⟨d,d',h1,h2,h3,h4⟩ := q.connected S ne proper
    have e := q.across_unique (d:=d) (d':=d') h3 h4
    exact Finset.card_pos.mpr ⟨d,(inL d).mpr ⟨h1,e ▸ h2⟩⟩
  -- Two sides would bound the same edge.
  have two : L.card ≠ 2 := by
    intro c
    obtain ⟨d,d',ne,e⟩ := Finset.card_eq_two.mp c
    have hd : d ∈ L := e ▸ Finset.mem_insert_self _ _
    have hd' : d' ∈ L := e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [inL] at hd hd'
    have va := vertex (q.tail d)
    have vb := vertex (q.head d)
    rw [e,Finset.sum_pair ne] at va vb
    rw [if_pos rfl,if_neg (q.ends_ne d).symm] at va
    rw [if_neg (q.ends_ne d),if_pos rfl] at vb
    have xa : q.tail d' = q.tail d ∨ q.head d' = q.tail d := by
      by_contra hx
      rw [not_or] at hx
      rw [if_neg hx.1,if_neg hx.2] at va
      exact absurd va (by decide)
    have xb : q.tail d' = q.head d ∨ q.head d' = q.head d := by
      by_contra hx
      rw [not_or] at hx
      rw [if_neg hx.1,if_neg hx.2] at vb
      exact absurd vb (by decide)
    rcases xa with t1|h1 <;> rcases xb with t2|h2
    · exact q.ends_ne d (t1.symm.trans t2)
    · exact ne (q.once _ _ t1.symm h2.symm)
    · exact hd.2 ((q.across_unique t2 h1) ▸ hd'.1)
    · exact q.ends_ne d (h1.symm.trans h2)
  obtain ⟨r,hr⟩ := even
  omega

/-- With an even number of faces, the faces can be matched in pairs that share an edge. -/
theorem mate (even : Even (Fintype.card F)) :
    ∃ m : F → F, Function.Involutive m ∧ ∀ f, m f ≠ f ∧ ∃ k, (q.across (f,k)).1 = m f :=
  Gluing.mate q.fourCut even
end Surface
end
end HexMesh.Cone.General

#print axioms HexMesh.Cone.General.Surface.fourCut
#print axioms HexMesh.Cone.General.Surface.mate
