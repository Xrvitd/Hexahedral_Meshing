import Cone.Current

namespace HexMesh.Cone
noncomputable section
open Set Filter Topology
open scoped Classical

namespace Trace
variable {I : Type} [Fintype I] {a : Atlas I} {K : Set Space}

private lemma nearby {U : Set Space} (hu : IsOpen U) {x : Space}
    (hx : x ∈ a.support) (h : x ∈ U) :
    ∃ y ∈ U, a.Off y ∧ 0 < a.count univ y := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have ne := reach_open (convex_convexHull ℝ _) (a.frame i).full hu hi h
  obtain ⟨z,⟨hz,hz'⟩,oz⟩ := a.choose_off _ (hu.inter isOpen_interior) ne
  exact ⟨z,hz,oz,a.count_pos (mem_iUnion.mpr ⟨i,interior_subset hz'⟩)⟩

private lemma outside (a : Atlas I) {U T : Set Space} (hu : IsOpen U) (ht : IsClosed T)
    {x p : Space} (ox : a.Off x) (hp : p ∈ frontier T) (pu : p ∈ U) :
    ∃ y ∈ U, y ∉ T ∧ a.Off y ∧ a.Generic x y := by
  have op := hu.inter ht.isOpen_compl
  have ne : (U ∩ Tᶜ).Nonempty := by
    by_contra h
    exact hp.2 (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hu.mem_nhds pu) (fun y hy => by
        by_contra hn; exact h ⟨y,hy,hn⟩)))
  obtain ⟨z,hz,gz⟩ := Atlas.choose_generic ox op ne
  obtain ⟨y,⟨⟨yu,yt⟩,gy⟩,oy⟩ := a.choose_off _
    (op.inter (Atlas.generic_open (a:=a) x)) ⟨z,hz,gz⟩
  exact ⟨y,yu,yt,oy,gy⟩

variable (b : Trace a K)
include b

lemma frontier : _root_.frontier a.support ⊆ _root_.frontier K := by
  intro p hp
  by_contra hn
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl p hn
  have hu : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  obtain ⟨x,hx,ox,cx⟩ := nearby Metric.isOpen_ball (a.compact_support.isClosed.frontier_subset hp) hu
  obtain ⟨y,hy,ny,oy,gy⟩ := outside a Metric.isOpen_ball a.compact_support.isClosed ox hp hu
  have h : ¬ Hits (_root_.frontier K) x y := by
    intro e
    obtain ⟨z,hz,he⟩ := e.within (ball_cv _ _) hx hy
    exact sub hz he
  have eq := a.delta ox oy gy
  rw [b.quiet _ _ _ h, a.count_zero ny] at eq
  omega

lemma contained (hk : IsClosed K) (cv : Convex ℝ K) {o : Space} (ho : o ∈ K) :
    a.support ⊆ K := by
  intro x hx
  by_cases e : x = o
  · rwa [e]
  obtain ⟨y,hy,t,⟨ht,ht'⟩,rfl⟩ := bounded_ray a.compact_support hx e
  exact cv ho (hk.frontier_subset (b.frontier hy)) (sub_nonneg.mpr ht') ht.le (by ring)

lemma anchor (hk : IsClosed K) (cv : Convex ℝ K) {o : Space} (ho : o ∈ K) :
    ∃ x ∈ interior K, a.Off x ∧ a.count univ x = 1 := by
  obtain ⟨p,hp,hp',U,hu,limit⟩ := b.one
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hu
  have pu : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have ne := reach_open (convex_convexHull ℝ _) (a.frame i).full Metric.isOpen_ball hi pu
  obtain ⟨x,⟨hx,hxi⟩,ox⟩ := a.choose_off _ (Metric.isOpen_ball.inter isOpen_interior) ne
  obtain ⟨y,hy,ny,oy,gy⟩ := outside a Metric.isOpen_ball hk ox hp' pu
  have h := b.contained hk cv ho
  refine ⟨x,interior_mono ((subset_iUnion (fun j => body (a.v j)) i).trans h) hxi,ox,?_⟩
  have eq := a.delta ox oy gy
  have p' := a.count_pos (mem_iUnion.mpr ⟨i,interior_subset hxi⟩)
  have bound := limit x (sub hx) y (sub hy)
  rw [a.count_zero (mt (@h y) ny)] at eq
  omega

omit b in
lemma no_hit {x y : Space} (cv : Convex ℝ K) (hx : x ∈ interior K) (hy : y ∈ interior K) :
    ¬Hits (_root_.frontier K) x y := by
  intro e
  obtain ⟨_,h,he⟩ := e.within cv.interior hx hy
  exact he.2 h

structure Ready (a : Atlas I) (K : Set Space) : Prop where
  convex : Convex ℝ K
  inside : a.support ⊆ K
  seed : ∃ x ∈ interior K, a.Off x ∧ a.count univ x = 1
  closed : Trace a K

lemma ready (hk : IsClosed K) (cv : Convex ℝ K) {o : Space} (ho : o ∈ K) :
    Ready a K := ⟨cv,b.contained hk cv ho,b.anchor hk cv ho,b⟩
end Trace

namespace Trace.Ready
variable {I : Type} [Fintype I] {a : Atlas I} {K : Set Space} (h : Ready a K)
include h
lemma single {x : Space} (hx : x ∈ interior K) (ox : a.Off x) :
    ∃! i, x ∈ body (a.v i) := by
  obtain ⟨y,hy,oy,cy⟩ := h.seed
  apply Atlas.occupied
  refine Eq.trans (a.link_count isOpen_interior ?_ hx hy ox oy) cy
  intro s hs t ht os ot g
  exact sub_eq_zero.mp ((a.delta os ot g).trans (h.closed.quiet _ _ _ (no_hit h.convex hs ht)))

lemma in_domain (i : I) : body (a.v i) ⊆ K := (subset_iUnion _ i).trans h.inside

lemma cover : K = a.support := by
  apply Set.Subset.antisymm _ h.inside
  intro p hp
  by_contra hn
  obtain ⟨x,hx,_⟩ := h.seed
  have op := a.compact_support.isClosed.isOpen_compl
  have ne := reach_open h.convex ⟨x,hx⟩ op hp hn
  obtain ⟨y,⟨hy,hi⟩,oy⟩ := a.choose_off _ (op.inter isOpen_interior) ne
  obtain ⟨i,hin,_⟩ := h.single hi oy
  exact hy (mem_iUnion.mpr ⟨i,hin⟩)

lemma disjoint {i j : I} (ne : i ≠ j) :
    Disjoint (interior (body (a.v i))) (interior (body (a.v j))) := by
  rw [Set.disjoint_left]
  intro p hi hj
  obtain ⟨z,⟨hz,hj'⟩,oz⟩ := a.choose_off _
    (isOpen_interior.inter isOpen_interior) ⟨p,hi,hj⟩
  exact ne ((h.single (interior_mono (h.in_domain i) hz) oz).unique
    (interior_subset hz) (interior_subset hj'))
end Trace.Ready
end
end HexMesh.Cone
