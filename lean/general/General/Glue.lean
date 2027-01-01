import General.Star

/-!
Solids that are not convex.

`glue`: meshes of finitely or infinitely many solids form a mesh of the union if the interiors of
the solids are disjoint and their boundary faces fit together. Every solid has a list of boundary
faces, each of them one whole cell face of its mesh, and a face of one solid meets a face of
another solid in a common face of both (`fit`). The solids need not be convex.

`cells`: a solid cut into convex cells. The boundary of every cell is an even star-shaped surface
of quadrilaterals in the sense of `Surface.Star`, and the quadrilaterals of different cells fit
together. Then `385 F/2` hexahedra for every cell with `F` quadrilaterals form a face-to-face mesh
of the union, which may have any shape and any topology.

`cellsView`: the same with cells that are star-shaped (`View`) and need not be convex.
-/
namespace HexMesh.Cone.General
open Set
noncomputable section

lemma wall_sub (v : Corner → Space) (s : Side) : wallQuad v s ⊆ body v :=
  convexHull_mono (image_subset_range _ _)

/-- Meshes of solids with disjoint interiors, whose boundary faces fit together. -/
theorem glue {A : Type} {I J : A → Type} (K : A → Set Space) (a : ∀ α, Atlas (I α))
    (Q : ∀ α, J α → Set Space)
    (m : ∀ α, Mesh (a α).v (K α))
    (apart : ∀ α β, α ≠ β → Disjoint (interior (K α)) (interior (K β)))
    (skin : ∀ α, frontier (K α) = ⋃ f, Q α f)
    (whole : ∀ α f, ∃ j w, wallQuad ((a α).v j) w = Q α f)
    (fit : ∀ α β, α ≠ β → ∀ f g, IsExtreme ℝ (Q α f) (Q α f ∩ Q β g)) :
    Mesh (fun x : Σ α, I α => (a x.1).v x.2) (⋃ α, K α) := by
  have sub (α : A) (i : I α) : body ((a α).v i) ⊆ K α := by
    rw [(m α).cover]
    exact subset_iUnion (fun i => body ((a α).v i)) i
  -- A common point of two cells in different solids lies on the boundary of both solids.
  have edge (α β : A) (ne : α ≠ β) (i : I α) (j : I β) (p : Space)
      (hi : p ∈ body ((a α).v i)) (hj : p ∈ body ((a β).v j)) : p ∈ frontier (K α) := by
    refine ⟨subset_closure (sub α i hi),fun hin => ?_⟩
    have cl : p ∈ closure (interior (body ((a β).v j))) := by
      have cv : Convex ℝ (body ((a β).v j)) := convex_convexHull ℝ _
      rw [cv.closure_interior_eq_closure_of_nonempty_interior ((m β).solid j)]
      exact subset_closure hj
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp cl _ isOpen_interior hin
    exact Set.disjoint_left.mp (apart α β ne) hz (interior_mono (sub β j) hz')
  -- The gluing step: both ends of a segment through a common point lie in the other cell.
  have step (α β : A) (ne : α ≠ β) (i : I α) (j : I β) (x y p : Space)
      (hx : x ∈ body ((a α).v i)) (hy : y ∈ body ((a α).v i))
      (hi : p ∈ body ((a α).v i)) (hj : p ∈ body ((a β).v j))
      (seg : p ∈ openSegment ℝ x y) : x ∈ body ((a β).v j) := by
    have pa := edge α β ne i j p hi hj
    have pb := edge β α ne.symm j i p hj hi
    rw [skin α,mem_iUnion] at pa
    rw [skin β,mem_iUnion] at pb
    obtain ⟨f,hf⟩ := pa
    obtain ⟨g,hg⟩ := pb
    obtain ⟨i',w,ef⟩ := whole α f
    obtain ⟨j',w',eg⟩ := whole β g
    have seg' : p ∈ openSegment ℝ y x := by rwa [openSegment_symm]
    have pi' : p ∈ body ((a α).v i') := wall_sub _ _ (ef ▸ hf)
    have pj' : p ∈ body ((a β).v j') := wall_sub _ _ (eg ▸ hg)
    -- Both ends lie in the cell behind the face `f`, then in the face `f`.
    have c1 := ((m α).contact i i').extreme
    have x1 := (c1.left_mem_of_mem_openSegment hx hy ⟨hi,pi'⟩ seg).2
    have y1 := (c1.left_mem_of_mem_openSegment hy hx ⟨hi,pi'⟩ seg').2
    have c2 := ((m α).wall i' w).extreme
    rw [ef] at c2
    have x2 := c2.left_mem_of_mem_openSegment x1 y1 hf seg
    have y2 := c2.left_mem_of_mem_openSegment y1 x1 hf seg'
    -- Then in the face `g` of the other solid, and in the cell behind it.
    have c3 := fit α β ne f g
    have x3 := (c3.left_mem_of_mem_openSegment x2 y2 ⟨hf,hg⟩ seg).2
    have y3 := (c3.left_mem_of_mem_openSegment y2 x2 ⟨hf,hg⟩ seg').2
    have x4 : x ∈ body ((a β).v j') := wall_sub _ _ (eg ▸ x3)
    have y4 : y ∈ body ((a β).v j') := wall_sub _ _ (eg ▸ y3)
    have c4 := ((m β).contact j' j).extreme
    exact (c4.left_mem_of_mem_openSegment x4 y4 ⟨pj',hj⟩ seg).2
  refine ⟨?_,fun x => (m x.1).solid x.2,fun x => (m x.1).corners x.2,
    fun x => (m x.1).vertices x.2,fun x => (m x.1).faces x.2,fun x => (m x.1).trace x.2,?_,?_⟩
  · ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨α,hp⟩
      rw [(m α).cover,mem_iUnion] at hp
      obtain ⟨i,hi⟩ := hp
      exact ⟨⟨α,i⟩,hi⟩
    · rintro ⟨⟨α,i⟩,hi⟩
      exact ⟨α,sub α i hi⟩
  · rintro ⟨α,i⟩ ⟨β,j⟩ ne
    by_cases e : α = β
    · subst e
      exact (m α).separate i j (fun h => ne (by rw [h]))
    · exact (apart α β e).mono (interior_mono (sub α i)) (interior_mono (sub β j))
  · rintro ⟨α,i⟩ ⟨β,j⟩
    by_cases e : α = β
    · subst e
      exact (m α).contact i j
    · refine cut_extreme ((a α).frame i)
        ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)) ⟨inter_subset_left,?_⟩
      intro x hx y hy p hp seg
      exact ⟨hx,step α β e i j x y p hx hy hp.1 hp.2 seg⟩

/-- A solid cut into cells. The boundary of every cell `α` is an oriented closed surface of
`2 n α` quadrilaterals with a two-colouring, star-shaped around a point `o α`, and `close` turns a
trace on the cell into a mesh. The interiors of the cells are disjoint and quadrilaterals of
different cells meet in common faces of both. Then `385 n α` hexahedra for every cell form a
face-to-face mesh of the union. Every quadrilateral of every cell is one whole face of a
hexahedron, no mesh vertex on the boundary of a cell is new, and every trilinear cell map is a
homeomorphism with a determinant of one sign. -/
theorem pieces {A : Type} {V F : A → Type} [∀ α, Fintype (F α)]
    (q : ∀ α, Surface (V α) (F α)) (P : ∀ α, V α → Space) (o : A → Space) (n : A → ℕ)
    (K : A → Set Space)
    (star : ∀ α, (q α).Star (P α) (o α))
    (card : ∀ α, Fintype.card (F α) = 2 * n α)
    (some : ∀ α, Nonempty (F α))
    (close : ∀ α (a : Atlas (Fin (385 * n α))), Trace a (K α) → Mesh a.v (K α))
    (skin : ∀ α, frontier (K α) = ⋃ f, (q α).face (P α) f)
    (extreme : ∀ α f g, f ≠ g →
      IsExtreme ℝ ((q α).face (P α) f) ((q α).face (P α) f ∩ (q α).face (P α) g))
    (proper : ∀ α f g, f ≠ g → ∃ x ∈ (q α).face (P α) f, x ∉ (q α).face (P α) g)
    (apart : ∀ α β, α ≠ β → Disjoint (interior (K α)) (interior (K β)))
    (fit : ∀ α β, α ≠ β → ∀ f g,
      IsExtreme ℝ ((q α).face (P α) f) ((q α).face (P α) f ∩ (q β).face (P β) g)) :
    ∃ t : (Σ α, Fin (385 * n α)) → Corner → Space, Mesh t (⋃ α, K α) ∧
      (∀ α f, ∃ j w, wallQuad (t ⟨α,j⟩) w = (q α).face (P α) f) ∧
      (∀ α j c, t ⟨α,j⟩ c ∈ frontier (K α) → ∃ f k, t ⟨α,j⟩ c = P α ((q α).corner f k)) ∧
      (∀ x, Trilinear.RegularQ1 (t x) ∧ Trilinear.HomeomorphicQ1 (t x)) := by
  choose a m full old using fun α => (star α).closes (card α) (some α).some (close α)
    (skin α) (extreme α) (proper α)
  refine ⟨fun x => (a x.1).v x.2,
    glue K a (fun α f => (q α).face (P α) f) m apart skin full fit,full,old,
    fun x => ⟨Trilinear.signed ((a x.1).frame x.2),Trilinear.physical ((a x.1).frame x.2)⟩⟩

/-- **A solid cut into convex cells.** Every cell is a compact convex solid as in
`Surface.Star.mesh`, and the conclusion is that of `pieces`. The union may have any shape and any
topology. -/
theorem cells {A : Type} {V F : A → Type} [∀ α, Fintype (F α)]
    (q : ∀ α, Surface (V α) (F α)) (P : ∀ α, V α → Space) (o : A → Space) (n : A → ℕ)
    (K : A → Set Space)
    (star : ∀ α, (q α).Star (P α) (o α))
    (card : ∀ α, Fintype.card (F α) = 2 * n α)
    (some : ∀ α, Nonempty (F α))
    (compact : ∀ α, IsCompact (K α)) (convex : ∀ α, Convex ℝ (K α)) (inside : ∀ α, o α ∈ K α)
    (skin : ∀ α, frontier (K α) = ⋃ f, (q α).face (P α) f)
    (extreme : ∀ α f g, f ≠ g →
      IsExtreme ℝ ((q α).face (P α) f) ((q α).face (P α) f ∩ (q α).face (P α) g))
    (proper : ∀ α f g, f ≠ g → ∃ x ∈ (q α).face (P α) f, x ∉ (q α).face (P α) g)
    (apart : ∀ α β, α ≠ β → Disjoint (interior (K α)) (interior (K β)))
    (fit : ∀ α β, α ≠ β → ∀ f g,
      IsExtreme ℝ ((q α).face (P α) f) ((q α).face (P α) f ∩ (q β).face (P β) g)) :
    ∃ t : (Σ α, Fin (385 * n α)) → Corner → Space, Mesh t (⋃ α, K α) ∧
      (∀ α f, ∃ j w, wallQuad (t ⟨α,j⟩) w = (q α).face (P α) f) ∧
      (∀ α j c, t ⟨α,j⟩ c ∈ frontier (K α) → ∃ f k, t ⟨α,j⟩ c = P α ((q α).corner f k)) ∧
      (∀ x, Trilinear.RegularQ1 (t x) ∧ Trilinear.HomeomorphicQ1 (t x)) :=
  pieces q P o n K star card some
    (fun α _ t => mesh_of_trace t (compact α).isClosed (convex α) (inside α))
    skin extreme proper apart fit

/-- **A solid cut into star-shaped cells.** The same with cells that need not be convex: every
cell is seen from its own interior point (`View`). -/
theorem cellsView {A : Type} {V F : A → Type} [∀ α, Fintype (F α)]
    (q : ∀ α, Surface (V α) (F α)) (P : ∀ α, V α → Space) (o : A → Space) (n : A → ℕ)
    (K : A → Set Space)
    (star : ∀ α, (q α).Star (P α) (o α))
    (card : ∀ α, Fintype.card (F α) = 2 * n α)
    (some : ∀ α, Nonempty (F α))
    (view : ∀ α, View (K α) (o α))
    (skin : ∀ α, frontier (K α) = ⋃ f, (q α).face (P α) f)
    (extreme : ∀ α f g, f ≠ g →
      IsExtreme ℝ ((q α).face (P α) f) ((q α).face (P α) f ∩ (q α).face (P α) g))
    (proper : ∀ α f g, f ≠ g → ∃ x ∈ (q α).face (P α) f, x ∉ (q α).face (P α) g)
    (apart : ∀ α β, α ≠ β → Disjoint (interior (K α)) (interior (K β)))
    (fit : ∀ α β, α ≠ β → ∀ f g,
      IsExtreme ℝ ((q α).face (P α) f) ((q α).face (P α) f ∩ (q β).face (P β) g)) :
    ∃ t : (Σ α, Fin (385 * n α)) → Corner → Space, Mesh t (⋃ α, K α) ∧
      (∀ α f, ∃ j w, wallQuad (t ⟨α,j⟩) w = (q α).face (P α) f) ∧
      (∀ α j c, t ⟨α,j⟩ c ∈ frontier (K α) → ∃ f k, t ⟨α,j⟩ c = P α ((q α).corner f k)) ∧
      (∀ x, Trilinear.RegularQ1 (t x) ∧ Trilinear.HomeomorphicQ1 (t x)) :=
  pieces q P o n K star card some (fun α _ t => mesh_of_view t (view α))
    skin extreme proper apart fit
end
end HexMesh.Cone.General

#print axioms HexMesh.Cone.General.glue
#print axioms HexMesh.Cone.General.cells
#print axioms HexMesh.Cone.General.cellsView
