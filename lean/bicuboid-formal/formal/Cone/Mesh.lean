import Cone.Cut
namespace HexMesh.Cone
noncomputable section

/-- Every cell is the indicated convex hull. All faces are precisely its
    subcubes (free/fixed bits). Contacts are whole faces, of either cell. -/
structure Mesh {I : Type} (v : I → Corner → Space) (K : Set Space) : Prop where
  cover : K = ⋃ i, body (v i)
  solid : ∀ i, (interior (body (v i))).Nonempty
  corners : ∀ i, Function.Injective (v i)
  vertices : ∀ i, (body (v i)).extremePoints ℝ = Set.range (v i)
  faces : ∀ i F, Cut (body (v i)) F ↔ ∃ P, Subcube P ∧ part (v i) P = F
  trace : ∀ i P, Subcube P → ∀ c, v i c ∈ part (v i) P ↔ P c
  separate : ∀ i j, i ≠ j → Disjoint (interior (body (v i))) (interior (body (v j)))
  contact : ∀ i j, Cut (body (v i)) (body (v i) ∩ body (v j))

theorem Fills.mesh {I : Type} [Fintype I] {a : Atlas I} {K : Set Space} (h : Fills a K) :
    Mesh a.v K :=
  ⟨h.cover,fun i => (a.frame i).full,fun i => (a.frame i).injective,
    fun i => (a.frame i).extremes,fun i => (a.frame i).all_faces,
    fun i _ hp => (a.frame i).trace hp,fun _ _ ne => h.disjoint ne,h.conforming⟩

theorem Table.mesh {d : Table} {g : Guide} (h : d.Valid) (p : d.Placed g) (u : Args) :
    Mesh (d.ptsAt u) (d.domain u g) := (Table.covers u h p).mesh

def squareCone : Set Space := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧
   p 0 + p 2 ≤ 1 ∧ p 1 + p 2 ≤ 1}

def simplex : Set Space := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧
   p 0 + p 1 + p 2 ≤ 1}

theorem domain_cone {d : Table} {g : Guide}
    (hc : g.m = 5)
    (h0 : d.plane 0 = ⟨K 0,K 0,K 1,K 0⟩)
    (h1 : d.plane 1 = ⟨K 0,K 1,K 0,K 0⟩)
    (h2 : d.plane 2 = ⟨K (-1),K 0,K (-1),K 1⟩)
    (h3 : d.plane 3 = ⟨K 0,K (-1),K (-1),K 1⟩)
    (h4 : d.plane 4 = ⟨K 1,K 0,K 0,K 0⟩) (u : Args) :
    d.domain u g = squareCone := by
  rcases g with ⟨n,m,i,p,w⟩
  dsimp only at hc
  subst m
  ext x
  simp only [Table.domain,Set.mem_setOf_eq,squareCone]
  constructor
  · intro h
    have a := h 0; have b := h 1; have c := h 2; have e := h 3; have f := h 4
    norm_num [h0,h1,h2,h3,h4,val,Args.form] at a b c e f
    exact ⟨f,b,a,by linarith,by linarith⟩
  · rintro ⟨a,b,c,e,f⟩ i
    fin_cases i <;> norm_num [h0,h1,h2,h3,h4,val,Args.form] <;> linarith

theorem domain_tet {d : Table} {g : Guide}
    (hc : g.m = 4)
    (h0 : d.plane 0 = ⟨K 0,K 0,K 1,K 0⟩)
    (h1 : d.plane 1 = ⟨K 0,K 1,K 0,K 0⟩)
    (h2 : d.plane 2 = ⟨K (-1),K (-1),K (-1),K 1⟩)
    (h3 : d.plane 3 = ⟨K 1,K 0,K 0,K 0⟩) (u : Args) :
    d.domain u g = simplex := by
  rcases g with ⟨n,m,i,p,w⟩
  dsimp only at hc
  subst m
  ext x
  simp only [Table.domain,Set.mem_setOf_eq,simplex]
  constructor
  · intro h
    have a := h 0; have b := h 1; have c := h 2; have e := h 3
    norm_num [h0,h1,h2,h3,val,Args.form] at a b c e
    exact ⟨e,b,a,by linarith⟩
  · rintro ⟨a,b,c,e⟩ i
    fin_cases i <;> norm_num [h0,h1,h2,h3,val,Args.form] <;> linarith

end
end HexMesh.Cone
