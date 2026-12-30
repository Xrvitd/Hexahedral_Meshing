import Cone.Mesh

namespace HexMesh.Cone
noncomputable section
open Set Filter Topology
open scoped Classical
variable {I : Type} [Fintype I] {a : Atlas I} {K : Set Space}

lemma ball_cv (p : Space) (r : ℝ) : Convex ℝ (Metric.ball p r) := by
  intro x hx y hy s t hs ht h
  rw [Metric.mem_ball,dist_eq_norm] at hx hy ⊢
  have e : s • x + t • y - p = s • (x-p) + t • (y-p) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,h,one_smul]
  rw [e]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg ht]
  rcases hs.eq_or_lt with e|e
  · rw [←e,show t=1 by linarith,zero_mul,zero_add,one_mul]
    exact hy
  · have a := mul_lt_mul_of_pos_left hx e
    have b := mul_le_mul_of_nonneg_left hy.le ht
    linarith only [a,b,congrArg (fun u : ℝ => u*r) h]

lemma sector_closed (v : Corner → Space) (s : Side) : IsClosed (sector v s) :=
  ((Set.toFinite {c | OnSide c s}).image v).isClosed_convexHull

namespace Fills
variable (h : Fills a K)
include h

lemma sealed_open {U : Set Space} (hu : IsOpen U) (cv : Convex ℝ U)
    {p : Space} (hp : p ∈ K) (pu : p ∈ U) (hs : a.Sealed U univ) : U ⊆ K := by
  obtain ⟨i,x,hi,_⟩ := h.pinned
  have ne := reach_open h.convex ⟨x,interior_mono (h.contained i) hi⟩ hu hp pu
  obtain ⟨z,⟨hz,hz'⟩,oz⟩ := a.choose_off _ (hu.inter isOpen_interior) ne
  obtain ⟨j,hj,uniq⟩ := h.one hz' oz
  have hz1 : a.count univ z = 1 := by
    rw [Atlas.count_single hj (fun k hk e => hk (uniq k e)),bit_yes (mem_univ _)]
  intro q hq
  by_contra hn
  have hc : IsClosed K := h.cover.symm ▸ isClosed_iUnion_of_finite a.closed_body
  obtain ⟨w,⟨hw,hn'⟩,ow⟩ := a.choose_off _ (hu.inter hc.isOpen_compl) ⟨q,hq,hn⟩
  have eq := Atlas.same_count hs cv hu hw hz ow oz
  obtain ⟨k,hk,_⟩ := Atlas.occupied (eq.trans hz1)
  exact hn' (h.contained k hk)

/-- The entire outside surface lies on unpaired walls, including its edges. -/
lemma outer {p : Space} (hp : p ∈ K) (hn : p ∉ interior K) :
    ∃ i s, a.nbr i s = none ∧ p ∈ sector (a.v i) s := by
  by_contra! no
  let W := {s : I × Side | a.nbr s.1 s.2 = none}
  let M := ⋃ q ∈ W, sector (a.v q.1) q.2
  have hm : IsClosed M := W.toFinite.isClosed_biUnion fun _ _ => sector_closed _ _
  have ha : p ∈ Mᶜ := by
    intro he
    obtain ⟨q,hq,hp'⟩ := mem_iUnion₂.mp he
    exact no q.1 q.2 hq hp'
  obtain ⟨r,hr,le⟩ := Metric.isOpen_iff.mp hm.isOpen_compl p ha
  have hs : a.Sealed (Metric.ball p r) univ := by
    intro i _ s z hz hq
    cases e : a.nbr i s with
    | some u => exact ⟨u.1,mem_univ _,u.2,rfl⟩
    | none => exact (le hz (mem_iUnion₂.mpr ⟨(i,s),e,hq⟩)).elim
  have h0 := h.sealed_open Metric.isOpen_ball (ball_cv _ _) hp (Metric.mem_ball_self hr) hs
  exact hn (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Metric.ball_mem_nhds _ hr) h0))

end Fills
end
end HexMesh.Cone
