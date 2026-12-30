import Cone.Cover

namespace HexMesh.Cone
noncomputable section
open Set
open scoped Classical
variable {I : Type}

namespace Atlas
variable (a : Atlas I)

def guardSet (p : Space) : Set Space :=
  ⋂ b : I × Side, {z | 0 < val (inward (a.f b.1) b.2) p → 0 < val (inward (a.f b.1) b.2) z}

lemma guard_mem (p : Space) : p ∈ a.guardSet p := mem_iInter.mpr fun _ => id
lemma guard_convex (p : Space) : Convex ℝ (a.guardSet p) := by
  intro x hx y hy s t hs ht e
  apply mem_iInter.mpr
  intro b h
  have h1 := mem_iInter.mp hx b h
  have h2 := mem_iInter.mp hy b h
  rw [val_blend _ _ _ _ _ e]
  rcases hs.eq_or_lt with rfl|hs
  · rw [zero_add] at e
    simpa [e] using h2
  · exact add_pos_of_pos_of_nonneg (mul_pos hs h1) (mul_nonneg ht h2.le)
lemma guard_open [Fintype I] (p : Space) : IsOpen (a.guardSet p) := by
  apply isOpen_iInter_of_finite
  intro b
  by_cases h : 0 < val (inward (a.f b.1) b.2) p
  · simp only [h,true_implies]
    exact isOpen_lt continuous_const (val_cont _)
  · simp [h]
end Atlas

namespace Fills
variable [Fintype I] {a : Atlas I} {K : Set Space} (h : Fills a K)
include h

lemma count_near (S : Set I) {p : Space} {i : I} (hp : p ∈ body (a.v i)) :
    ∃ x ∈ a.guardSet p ∩ interior K, a.Off x ∧ a.count S x = bit (i ∈ S) := by
  have ne := reach_open (convex_convexHull ℝ _) (a.frame i).full (a.guard_open p) hp (a.guard_mem p)
  obtain ⟨x,⟨hg,hx⟩,ho⟩ := a.choose_off _ ((a.guard_open p).inter isOpen_interior) ne
  have hin := interior_mono (h.contained i) hx
  refine ⟨x,⟨hg,hin⟩,ho,Atlas.count_single (interior_subset hx) ?_ S⟩
  intro j hj he
  exact hj ((h.one hin ho).unique he (interior_subset hx))

lemma neighborhood (S : Set I) {p : Space} {i j : I}
    (hs : a.Sealed (a.guardSet p ∩ interior K) S)
    (hi : p ∈ body (a.v i)) (hj : p ∈ body (a.v j)) (he : i ∈ S) : j ∈ S := by
  obtain ⟨x,hx,ox,ex⟩ := h.count_near S hi
  obtain ⟨y,hy,oy,ey⟩ := h.count_near S hj
  have r := Atlas.same_count hs ((a.guard_convex p).inter h.convex.interior)
      ((a.guard_open p).inter isOpen_interior) hx hy ox oy
  by_contra hn
  rw [ex,ey,bit_yes he,bit_no hn] at r
  contradiction

theorem extreme (i j : I) :
    IsExtreme ℝ (body (a.v i)) (body (a.v i) ∩ body (a.v j)) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy p hp hseg
  let S := {k | x ∈ body (a.v k) ∧ y ∈ body (a.v k)}
  have hs : a.Sealed (a.guardSet p ∩ interior K) S := by
    intro k hk s z hz hq
    obtain ⟨l,_,t,e⟩ := h.closed k (mem_univ k) s z hz.2 hq
    have ep : p ∈ body (a.v k) := by
      obtain ⟨u,v,hu,hv,he,rfl⟩ := hseg
      exact convex_convexHull ℝ _ hk.1 hk.2 hu.le hv.le he
    have cut : Cut (body (a.v k)) (sector (a.v k) s) :=
      ⟨inward (a.f k) s,fun _ hw => (a.frame k).half hw s,(a.frame k).side_eq s⟩
    have on : p ∈ sector (a.v k) s := by
      unfold sector at hq ⊢
      rw [←(a.frame k).side_eq] at hq ⊢
      refine ⟨ep,le_antisymm (le_of_not_gt ?_) ((a.frame k).half ep s)⟩
      intro hi
      exact (mem_iInter.mp hz.1 (k,s) hi).ne' hq.2
    have hsub : sector (a.v k) s ⊆ body (a.v l) := by
      rw [(a.paired e).2.2.1,sector,←(a.frame l).side_eq]
      exact fun _ h => h.1
    exact ⟨l,⟨hsub (cut.extreme.left_mem_of_mem_openSegment hk.1 hk.2 on hseg),
      hsub (cut.extreme.left_mem_of_mem_openSegment hk.2 hk.1 on (by rwa [openSegment_symm]))⟩,t,e⟩
  have hj := h.neighborhood S hs hp.1 hp.2 ⟨hx,hy⟩
  exact ⟨hx,hj.1⟩
end Fills
end
end HexMesh.Cone
