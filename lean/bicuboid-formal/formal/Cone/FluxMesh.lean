import Cone.Balance

namespace HexMesh.Cone
noncomputable section
open Set
open scoped Classical

namespace Trace.Ready
variable {I : Type} [Fintype I] {a : Atlas I} {K : Set Space} (h : Ready a K)
include h

lemma close_count (S : Set I) {p : Space} {i : I} (hp : p ∈ body (a.v i)) :
    ∃ x ∈ a.guardSet p ∩ interior K, a.Off x ∧ a.count S x = bit (i ∈ S) := by
  have ne := reach_open (convex_convexHull ℝ _) (a.frame i).full (a.guard_open p) hp (a.guard_mem p)
  obtain ⟨x,⟨hg,hx⟩,ho⟩ := a.choose_off _ ((a.guard_open p).inter isOpen_interior) ne
  have hin := interior_mono (h.in_domain i) hx
  refine ⟨x,⟨hg,hin⟩,ho,Atlas.count_single (interior_subset hx) ?_ S⟩
  intro j hj he
  exact hj ((h.single hin ho).unique he (interior_subset hx))

/- Near p, a wall of a carrier which is crossed actually contains both endpoints.
    Consequently the same unsigned mask on *walls* counts exactly the carriers. -/
omit h [Fintype I] in
lemma carrier {x y p z : Space} (hp : p ∈ openSegment ℝ x y) (hz : z ∈ a.guardSet p)
    (i : I) (s : Side) (he : z ∈ sector (a.v i) s) :
    x ∈ sector (a.v i) s ∧ y ∈ sector (a.v i) s ↔
      x ∈ body (a.v i) ∧ y ∈ body (a.v i) := by
  have cut : Cut (body (a.v i)) (sector (a.v i) s) :=
    ⟨inward (a.f i) s,fun _ hw => (a.frame i).half hw s,(a.frame i).side_eq s⟩
  refine ⟨fun h => ⟨cut.extreme.subset h.1,cut.extreme.subset h.2⟩,?_⟩
  rintro ⟨hx,hy⟩
  have ep : p ∈ body (a.v i) := by
    obtain ⟨u,v,hu,hv,eq,rfl⟩ := hp
    exact convex_convexHull ℝ _ hx hy hu.le hv.le eq
  have on : p ∈ sector (a.v i) s := by
    unfold sector at he ⊢
    rw [←(a.frame i).side_eq] at he ⊢
    refine ⟨ep,le_antisymm (le_of_not_gt ?_) ((a.frame i).half ep s)⟩
    intro hi
    exact (mem_iInter.mp hz (i,s) hi).ne' he.2
  exact ⟨cut.extreme.left_mem_of_mem_openSegment hx hy on hp,
    cut.extreme.left_mem_of_mem_openSegment hy hx on (by rwa [openSegment_symm])⟩

theorem extreme (i j : I) :
    IsExtreme ℝ (body (a.v i)) (body (a.v i) ∩ body (a.v j)) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy p hp hseg
  let S := {k | x ∈ body (a.v k) ∧ y ∈ body (a.v k)}
  let g := fun F : Set Space => x ∈ F ∧ y ∈ F
  obtain ⟨u,hu,ou,eu⟩ := h.close_count S hp.1
  obtain ⟨v,hv,ov,ev⟩ := h.close_count S hp.2
  have eq : a.count S u = a.count S v := by
    apply a.link_count ((a.guard_open p).inter isOpen_interior) _ hu hv ou ov
    rintro r ⟨hr,kr⟩ t ⟨ht,kt⟩ or' ot gen
    apply sub_eq_zero.mp
    refine (a.change or' ot gen g S ?_).trans (h.closed.quiet _ _ _ (no_hit h.convex kr kt))
    intro k s hit
    obtain ⟨z,hz,hf⟩ := hit.within (a.guard_convex p) hr ht
    exact carrier hseg hz k s hf
  have hi : i ∈ S := ⟨hx,hy⟩
  by_cases hj : j ∈ S
  · exact ⟨hx,hj.1⟩
  rw [eu,ev,bit_yes hi,bit_no hj] at eq
  contradiction

theorem mesh : Mesh a.v K :=
  ⟨h.cover,fun i => (a.frame i).full,fun i => (a.frame i).injective,
   fun i => (a.frame i).extremes,fun i => (a.frame i).all_faces,
   fun i _ hp => (a.frame i).trace hp,fun _ _ ne => h.disjoint ne,
   fun i j => cut_extreme (a.frame i) ((convex_convexHull _ _).inter
     (convex_convexHull _ _)) (h.extreme i j)⟩

end Trace.Ready

/-- A global certificate with arbitrary wall weights gives a face-to-face mesh.
    The weights are essential for the assertion on lower-dimensional contacts. -/
theorem mesh_of_trace {I : Type} [Fintype I] {a : Atlas I} {K : Set Space}
    (t : Trace a K) (hk : IsClosed K) (cv : Convex ℝ K) {o : Space} (ho : o ∈ K) :
    Mesh a.v K := (t.ready hk cv ho).mesh
end
end HexMesh.Cone
#print axioms HexMesh.Cone.mesh_of_trace
