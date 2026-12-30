import Cone.Inside
namespace HexMesh.Cone
noncomputable section
open Filter Topology Set
open scoped Classical

lemma reach_open {U S : Set Space} (cv : Convex ℝ S) (h : (interior S).Nonempty)
    (ho : IsOpen U) {p : Space} (hp : p ∈ S) (hu : p ∈ U) : (U ∩ interior S).Nonempty := by
  obtain ⟨x,hx⟩ := h
  have ct : Continuous (mix p x) :=
    (continuous_const.sub continuous_id').smul continuous_const |>.add
      (continuous_id'.smul continuous_const)
  have he := ct.tendsto 0
  rw [show mix p x 0 = p by simp [mix]] at he
  have ht : Tendsto (mix p x) (𝓝[>] (0:ℝ)) (𝓝 p) := tendsto_nhdsWithin_of_tendsto_nhds he
  have le : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,t0,t1,e⟩ := (eventually_mem_nhdsWithin.and (le.and (ht.eventually (ho.mem_nhds hu)))).exists
  refine ⟨mix p x t,e,?_⟩
  rw [mix,add_comm]
  exact cv.combo_interior_self_mem_interior hx hp t0 (sub_nonneg.mpr t1.le) (by ring)

variable {I : Type} [Fintype I] {a : Atlas I} {K : Set Space}

namespace Atlas
lemma count_single {i : I} {z : Space} (hi : z ∈ body (a.v i))
    (hj : ∀ j, j ≠ i → z ∉ body (a.v j)) (S : Set I) :
    a.count S z = bit (i ∈ S) := by
  unfold count
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ ne
    simp [hj j ne,bit]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma occupied {z : Space} (h : a.count univ z = 1) :
    ∃! i, z ∈ body (a.v i) := by
  have ex : ∃ i, z ∈ body (a.v i) := by
    by_contra! hn
    simp [count,hn,bit] at h
  obtain ⟨i,hi⟩ := ex
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra e
  let s : Finset I := {i,j}
  let w := fun k => bit (k ∈ (univ : Set I) ∧ z ∈ body (a.v k))
  have le : (∑ k ∈ s, w k) ≤ ∑ k, w k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro k _ _
      unfold w bit
      split <;> norm_num)
  have hl : (∑ k ∈ s,w k) = 2 := by
    unfold s
    rw [Finset.sum_insert (by simpa using (Ne.symm e)),Finset.sum_singleton]
    norm_num [w,hi,hj,bit]
  change (∑ k, w k) = 1 at h
  rw [hl,h] at le
  norm_num at le

omit [Fintype I] in
lemma closed_body (a : Atlas I) (i : I) : IsClosed (body (a.v i)) :=
  (Set.finite_range _).isClosed_convexHull
end Atlas

namespace Fills
variable (h : Fills a K)
include h
lemma one {z : Space} (hz : z ∈ interior K) (oz : a.Off z) : ∃! i, z ∈ body (a.v i) := by
  obtain ⟨i,x,hi,hj⟩ := h.pinned
  let U := interior (body (a.v i)) ∩ ⋂ j : {j // j ≠ i}, (body (a.v j.val))ᶜ
  have ho : IsOpen U := isOpen_interior.inter
    (isOpen_iInter_of_finite fun j => (a.closed_body _).isOpen_compl)
  have hx : x ∈ U := ⟨hi,mem_iInter.mpr (fun j => hj _ j.property)⟩
  obtain ⟨y,⟨hy,he⟩,oy⟩ := a.choose_off U ho ⟨x,hx⟩
  have on : ∀ j, j ≠ i → y ∉ body (a.v j) := fun j e => mem_iInter.mp he ⟨j,e⟩
  have cy := Atlas.count_single (a:=a) (i:=i) (z:=y) (interior_subset hy) on univ
  apply Atlas.occupied
  rw [Atlas.same_count h.closed h.convex.interior isOpen_interior hz
      (interior_mono (h.contained i) hy) oz oy,cy]
  exact bit_yes (mem_univ _)

theorem cover : K = ⋃ i, body (a.v i) := by
  apply Set.Subset.antisymm _ (iUnion_subset h.contained)
  have hc := isClosed_iUnion_of_finite a.closed_body
  intro p hp
  by_contra hn
  obtain ⟨i,x,hi,_⟩ := h.pinned
  have op := hc.isOpen_compl
  have hx : x ∈ interior K := interior_mono (h.contained i) hi
  have ne := reach_open h.convex ⟨x,hx⟩ op hp hn
  obtain ⟨z,⟨hz,hz'⟩,oz⟩ := a.choose_off _ (op.inter isOpen_interior) ne
  obtain ⟨j,hj,_⟩ := h.one hz' oz
  exact hz (mem_iUnion.mpr ⟨j,hj⟩)

theorem disjoint {i j : I} (ne : i ≠ j) :
    Disjoint (interior (body (a.v i))) (interior (body (a.v j))) := by
  rw [Set.disjoint_left]
  intro p hi hj
  obtain ⟨z,⟨hz,hj'⟩,oz⟩ := a.choose_off _
    (isOpen_interior.inter isOpen_interior) ⟨p,hi,hj⟩
  exact ne ((h.one (interior_mono (h.contained i) hz) oz).unique
    (interior_subset hz) (interior_subset hj'))

end Fills
end
end HexMesh.Cone
