import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
Quadrilaterals glued along their sides, and a matching of the faces in adjacent pairs.

Every face has four sides and every side is glued to exactly one other side. If every nonempty
proper set of faces is left by at least four sides, and the number of faces is even, the faces can
be matched in pairs that share a side. This is Tutte's theorem: after the removal of a set `u` of
faces, every component with an odd number of faces is left by at least four sides, all of them
glued to sides of `u`, and `u` has only `4 |u|` sides.

No geometry is used here.
-/
namespace HexMesh.Cone.General
open Finset

/-- The sides of the faces, glued in pairs. -/
structure Gluing (F : Type) where
  across : F × Fin 4 → F × Fin 4
  back : Function.Involutive across

namespace Gluing
variable {F : Type} (g : Gluing F)

/-- Two different faces are adjacent if a side of one is glued to a side of the other. -/
def graph : SimpleGraph F where
  Adj f h := f ≠ h ∧ ∃ k, (g.across (f,k)).1 = h
  symm := by
    rintro f h ⟨ne,k,e⟩
    refine ⟨ne.symm,(g.across (f,k)).2,?_⟩
    have t : (h,(g.across (f,k)).2) = g.across (f,k) := Prod.ext e.symm rfl
    rw [t,g.back]
  loopless := fun _ h => h.1 rfl

/-- The sides of the faces in `S` that are glued to faces outside `S`. -/
def leaving (S : Set F) : Set (F × Fin 4) := {d | d.1 ∈ S ∧ (g.across d).1 ∉ S}

/-- Every nonempty proper set of faces is left by at least four sides. -/
def FourCut : Prop := ∀ S : Set F, S.Nonempty → S ≠ Set.univ → 4 ≤ (g.leaving S).ncard

variable {g} [Fintype F]

theorem matching (cut : g.FourCut) (even : Even (Fintype.card F)) :
    ∃ M : g.graph.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u viol
  unfold SimpleGraph.IsTutteViolator at viol
  let H := ((⊤ : g.graph.Subgraph).deleteVerts u).coe
  let S : H.ConnectedComponent → Set F := fun c => Subtype.val '' c.supp
  have off (x : ((⊤ : g.graph.Subgraph).deleteVerts u).verts) : x.val ∉ u := by
    have h : x.val ∈ (⊤ : g.graph.Subgraph).verts \ u := x.2
    exact h.2
  -- A side that leaves a component is glued to a side of `u`.
  have lands (c : H.ConnectedComponent) (d : F × Fin 4) (h1 : d.1 ∈ S c)
      (h2 : (g.across d).1 ∉ S c) : (g.across d).1 ∈ u := by
    by_contra hn
    obtain ⟨x,hx,ex⟩ := h1
    let y : ((⊤ : g.graph.Subgraph).deleteVerts u).verts :=
      ⟨(g.across d).1,by rw [SimpleGraph.Subgraph.deleteVerts_verts]; exact ⟨trivial,hn⟩⟩
    have ne : x.val ≠ (g.across d).1 := fun e => h2 ⟨x,hx,e⟩
    have adj : H.Adj x y := by
      change ((⊤ : g.graph.Subgraph).deleteVerts u).Adj x.val (g.across d).1
      rw [SimpleGraph.Subgraph.deleteVerts_adj]
      refine ⟨trivial,off x,trivial,hn,?_⟩
      rw [SimpleGraph.Subgraph.top_adj]
      refine ⟨ne,d.2,?_⟩
      rw [ex]
    apply h2
    refine ⟨y,?_,rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx]
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm
  -- An odd component is not everything, because the number of faces is even.
  have proper (c : H.ConnectedComponent) (hc : c ∈ H.oddComponents) : S c ≠ Set.univ := by
    intro e
    have n : c.supp.ncard = Fintype.card F := by
      rw [← Set.ncard_image_of_injective c.supp Subtype.val_injective]
      change (S c).ncard = _
      rw [e,Set.ncard_univ,Nat.card_eq_fintype_card]
    have odd : Odd c.supp.ncard := hc
    rw [n] at odd
    exact (Nat.not_even_iff_odd.mpr odd) even
  have filled (c : H.ConnectedComponent) : (S c).Nonempty := by
    obtain ⟨x,hx⟩ := c.nonempty_supp
    exact ⟨x.val,x,hx,rfl⟩
  -- The sides of `u` glued to a component.
  let D : H.ConnectedComponent → Finset (F × Fin 4) := fun c =>
    univ.filter (fun d => d.1 ∈ u ∧ (g.across d).1 ∈ S c)
  have four (c : H.ConnectedComponent) (hc : c ∈ H.oddComponents) : 4 ≤ (D c).card := by
    refine (cut (S c) (filled c) (proper c hc)).trans ?_
    rw [← Set.ncard_coe_finset (D c)]
    apply Set.ncard_le_ncard_of_injOn g.across _ (g.back.injective.injOn) (Finset.finite_toSet _)
    intro d hd
    simp only [D,Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_setOf_eq]
    exact ⟨lands c d hd.1 hd.2,by rw [g.back]; exact hd.1⟩
  have apart (c c' : H.ConnectedComponent) (ne : c ≠ c') : Disjoint (D c) (D c') := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
    obtain ⟨x,hx,ex⟩ := h1.2
    obtain ⟨y,hy,ey⟩ := h2.2
    have same : x = y := Subtype.ext (ex.trans ey.symm)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hy
    exact ne (by rw [← hx,← hy,same])
  let O : Finset H.ConnectedComponent := (Set.toFinite H.oddComponents).toFinset
  have inO (c : H.ConnectedComponent) (hc : c ∈ O) : c ∈ H.oddComponents :=
    (Set.Finite.mem_toFinset _).mp hc
  have total : (O.biUnion D).card = ∑ c ∈ O, (D c).card :=
    Finset.card_biUnion (fun c _ c' _ ne => apart c c' ne)
  have lower : O.card * 4 ≤ ∑ c ∈ O, (D c).card := by
    have h := Finset.card_nsmul_le_sum O (fun c => (D c).card) 4 (fun c hc => four c (inO c hc))
    simpa using h
  have upper : (O.biUnion D).card ≤ u.ncard * 4 := by
    have sub : O.biUnion D ⊆ (Set.toFinite u).toFinset ×ˢ (univ : Finset (Fin 4)) := by
      intro d hd
      obtain ⟨c,_,hd⟩ := Finset.mem_biUnion.mp hd
      simp only [D,Finset.mem_filter,Finset.mem_univ,true_and] at hd
      rw [Finset.mem_product]
      exact ⟨(Set.Finite.mem_toFinset _).mpr hd.1,Finset.mem_univ _⟩
    have h := Finset.card_le_card sub
    rwa [Finset.card_product,Finset.card_univ,Fintype.card_fin,
      ← Set.ncard_eq_toFinset_card u] at h
  have count : H.oddComponents.ncard = O.card := Set.ncard_eq_toFinset_card _
  have h : O.card * 4 ≤ u.ncard * 4 := lower.trans (total ▸ upper)
  change u.ncard < H.oddComponents.ncard at viol
  omega

/-- The matching as a map. Every face goes to another face with a common side, and back. -/
theorem mate (cut : g.FourCut) (even : Even (Fintype.card F)) :
    ∃ m : F → F, Function.Involutive m ∧ ∀ f, m f ≠ f ∧ ∃ k, (g.across (f,k)).1 = m f := by
  obtain ⟨M,hM⟩ := matching cut even
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose m hm using hM
  refine ⟨m,fun f => ?_,fun f => ?_⟩
  · exact ((hm (m f)).2 f (hm f).1.symm).symm
  · have adj := M.adj_sub (hm f).1
    exact ⟨adj.1.symm,adj.2⟩
end Gluing
end HexMesh.Cone.General

#print axioms HexMesh.Cone.General.Gluing.matching
#print axioms HexMesh.Cone.General.Gluing.mate
