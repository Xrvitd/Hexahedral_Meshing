import Cone.FluxMesh

/-!
Solids that are star-shaped but not convex.

The core closes a trace to a mesh on a convex solid (`mesh_of_trace`). Convexity is used there to
join two interior points by one segment. Here the solid only has to be seen from one interior
point (`View`): every boundary point is joined to the viewpoint by a segment whose other points are
interior. Two interior points are then joined by a path of segments in the interior, and the count
of cells is constant on a connected piece of an open set that does not meet the boundary.
-/
namespace HexMesh.Cone.General
noncomputable section
open Set Filter Topology
open scoped Classical

variable {I : Type} [Fintype I] {a : Atlas I} {K : Set Space} {o : Space}

/-- The count is constant on a connected piece of an open set if it does not change along generic
segments inside the balls of the set. -/
lemma link {S : Set I} {G : Set Space} (op : IsOpen G)
    (step : ∀ z r, Metric.ball z r ⊆ G → ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
      a.Off x → a.Off y → a.Generic x y → a.count S x = a.count S y)
    {x y : Space} (hx : x ∈ G) (hy : y ∈ connectedComponentIn G x) (ox : a.Off x)
    (oy : a.Off y) : a.count S x = a.count S y := by
  have loc (z : Space) (hz : z ∈ G) : ∃ r > 0, ∀ u ∈ Metric.ball z r, ∀ w ∈ Metric.ball z r,
      a.Off u → a.Off w → a.count S u = a.count S w := by
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op z hz
    exact ⟨r,hr,fun u hu w hw ou ow =>
      a.link_count Metric.isOpen_ball (step z r sub) hu hw ou ow⟩
  let c := a.count S x
  let A : Set Space := {z | ∃ r > 0, ∀ w ∈ Metric.ball z r, a.Off w → a.count S w = c}
  let B : Set Space := {z | ∃ r > 0, ∀ w ∈ Metric.ball z r, a.Off w → a.count S w ≠ c}
  have inner {z z' : Space} {r : ℝ} (h : z' ∈ Metric.ball z r) :
      0 < r - dist z' z ∧ Metric.ball z' (r - dist z' z) ⊆ Metric.ball z r :=
    ⟨sub_pos.mpr (Metric.mem_ball.mp h),Metric.ball_subset_ball' (by linarith)⟩
  have oA : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨r,hr,all⟩
    refine ⟨r,hr,fun z' h => ?_⟩
    obtain ⟨p,sub⟩ := inner h
    exact ⟨_,p,fun w hw => all w (sub hw)⟩
  have oB : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro z ⟨r,hr,all⟩
    refine ⟨r,hr,fun z' h => ?_⟩
    obtain ⟨p,sub⟩ := inner h
    exact ⟨_,p,fun w hw => all w (sub hw)⟩
  have cov : connectedComponentIn G x ⊆ A ∪ B := by
    intro z hz
    obtain ⟨r,hr,same⟩ := loc z (connectedComponentIn_subset G x hz)
    obtain ⟨w,hw,ow⟩ := a.choose_off _ Metric.isOpen_ball ⟨z,Metric.mem_ball_self hr⟩
    by_cases e : a.count S w = c
    · exact .inl ⟨r,hr,fun u hu ou => (same u hu w hw ou ow).trans e⟩
    · exact .inr ⟨r,hr,fun u hu ou k => e ((same u hu w hw ou ow).symm.trans k)⟩
  have xA : x ∈ A := by
    obtain ⟨r,hr,same⟩ := loc x hx
    exact ⟨r,hr,fun w hw ow => same w hw x (Metric.mem_ball_self hr) ow ox⟩
  have yA : y ∈ A := by
    rcases cov hy with h|h
    · exact h
    exfalso
    obtain ⟨z,-,⟨r1,h1,e1⟩,⟨r2,h2,e2⟩⟩ := isPreconnected_connectedComponentIn A B oA oB cov
      ⟨x,mem_connectedComponentIn hx,xA⟩ ⟨y,hy,h⟩
    obtain ⟨w,hw,ow⟩ := a.choose_off _ Metric.isOpen_ball
      ⟨z,Metric.mem_ball_self (lt_min h1 h2)⟩
    exact e2 w (Metric.ball_subset_ball (min_le_right _ _) hw) ow
      (e1 w (Metric.ball_subset_ball (min_le_left _ _) hw) ow)
  obtain ⟨r,hr,all⟩ := yA
  exact (all y (Metric.mem_ball_self hr) oy).symm

lemma mix_self (x : Space) (s : ℝ) : mix x x s = x := by
  rw [mix,← add_smul,sub_add_cancel,one_smul]

lemma mix_one (x y : Space) : mix x y 1 = y := by simp [mix]

lemma mix_mix (x y : Space) (t s : ℝ) : mix x (mix x y t) s = mix x y (s*t) := by
  simp only [mix]
  module

/-- A point of the solid moved towards the viewpoint lies in the interior. -/
lemma shrink (v : View K o) {x : Space} (hx : x ∈ K) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    mix o x s ∈ interior K := by
  by_cases e : x = o
  · rw [e,mix_self]
    exact v.center
  obtain ⟨y,hy,t,⟨ht,ht'⟩,rfl⟩ := v.extend hx e
  rw [mix_mix]
  exact v.see y hy _ ⟨mul_nonneg h0 ht.le,(mul_le_of_le_one_right h0 ht').trans_lt h1⟩

/-- The interior is seen from the viewpoint. -/
lemma seg_in (v : View K o) {x : Space} (hx : x ∈ interior K) :
    segment ℝ o x ⊆ interior K := by
  rintro z ⟨p,q,hp,hq,e,rfl⟩
  obtain rfl : p = 1 - q := by linarith
  by_cases h : q < 1
  · exact shrink v (interior_subset hx) hq h
  · obtain rfl : q = 1 := by linarith
    simpa using hx

/-- Every point of the solid is a limit of interior points. -/
lemma dense (v : View K o) {p : Space} (hp : p ∈ K) : p ∈ closure (interior K) := by
  have c : Tendsto (mix o p) (𝓝[<] 1) (𝓝 p) := by
    have h := ((mix_cont o p).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    rwa [mix_one] at h
  refine mem_closure_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  exact shrink v hp hs.1.le hs.2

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

section
variable (b : Trace a K) (v : View K o)
include b v

lemma contained : a.support ⊆ K := by
  intro x hx
  by_cases e : x = o
  · rw [e]
    exact interior_subset v.center
  obtain ⟨y,hy,t,⟨ht,ht'⟩,rfl⟩ := bounded_ray a.compact_support hx e
  have yk : y ∈ frontier K := b.frontier hy
  by_cases lt : t < 1
  · exact interior_subset (v.see y yk t ⟨ht.le,lt⟩)
  · obtain rfl : t = 1 := by linarith
    rw [mix_one]
    exact v.compact.isClosed.frontier_subset yk

lemma in_domain (i : I) : body (a.v i) ⊆ K :=
  (subset_iUnion (fun j => body (a.v j)) i).trans (contained b v)

lemma anchor : ∃ x ∈ interior K, a.Off x ∧ a.count univ x = 1 := by
  obtain ⟨p,hp,hp',U,hu,limit⟩ := b.one
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hu
  have pu : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have ne := reach_open (convex_convexHull ℝ _) (a.frame i).full Metric.isOpen_ball hi pu
  obtain ⟨x,⟨hx,hxi⟩,ox⟩ := a.choose_off _ (Metric.isOpen_ball.inter isOpen_interior) ne
  obtain ⟨y,hy,ny,oy,gy⟩ := outside a Metric.isOpen_ball v.compact.isClosed ox hp' pu
  have h := contained b v
  refine ⟨x,interior_mono (in_domain b v i) hxi,ox,?_⟩
  have eq := a.delta ox oy gy
  have p' := a.count_pos (mem_iUnion.mpr ⟨i,interior_subset hxi⟩)
  have bound := limit x (sub hx) y (sub hy)
  rw [a.count_zero (mt (@h y) ny)] at eq
  omega

/-- A point of the interior off all wall planes lies in exactly one cell. -/
lemma single {x : Space} (hx : x ∈ interior K) (ox : a.Off x) : ∃! i, x ∈ body (a.v i) := by
  obtain ⟨y,hy,oy,cy⟩ := anchor b v
  apply Atlas.occupied
  refine Eq.trans (link isOpen_interior ?_ hx ?_ ox oy) cy
  · intro z r sub s hs t ht os ot g
    refine sub_eq_zero.mp ((a.delta os ot g).trans (b.quiet _ _ _ ?_))
    intro e
    obtain ⟨_,h,he⟩ := e.within (ball_cv _ _) hs ht
    exact he.2 (sub h)
  · have pre : IsPreconnected (segment ℝ o x ∪ segment ℝ o y) :=
      IsPreconnected.union o (left_mem_segment ℝ o x) (left_mem_segment ℝ o y)
        (convex_segment o x).isPreconnected (convex_segment o y).isPreconnected
    exact pre.subset_connectedComponentIn (.inl (right_mem_segment ℝ o x))
      (union_subset (seg_in v hx) (seg_in v hy)) (.inr (right_mem_segment ℝ o y))

lemma cover : K = a.support := by
  apply Subset.antisymm _ (contained b v)
  intro p hp
  by_contra hn
  have op := a.compact_support.isClosed.isOpen_compl
  obtain ⟨y,⟨hy,hi⟩,oy⟩ := a.choose_off _ (op.inter isOpen_interior)
    (mem_closure_iff.mp (dense v hp) _ op hn)
  obtain ⟨i,hin,_⟩ := single b v hi oy
  exact hy (mem_iUnion.mpr ⟨i,hin⟩)

lemma disjoint {i j : I} (ne : i ≠ j) :
    Disjoint (interior (body (a.v i))) (interior (body (a.v j))) := by
  rw [Set.disjoint_left]
  intro p hi hj
  obtain ⟨z,⟨hz,hj'⟩,oz⟩ := a.choose_off _
    (isOpen_interior.inter isOpen_interior) ⟨p,hi,hj⟩
  exact ne ((single b v (interior_mono (in_domain b v i) hz) oz).unique
    (interior_subset hz) (interior_subset hj'))

/-- Near a point of a cell there are interior points where the cell is the only one. -/
lemma near_count (S : Set I) {N : Set Space} (on : IsOpen N) {p : Space} (pn : p ∈ N) {i : I}
    (hp : p ∈ body (a.v i)) :
    ∃ x ∈ N ∩ interior K, a.Off x ∧ a.count S x = bit (i ∈ S) := by
  have ne := reach_open (convex_convexHull ℝ _) (a.frame i).full on hp pn
  obtain ⟨x,⟨hg,hx⟩,ho⟩ := a.choose_off _ (on.inter isOpen_interior) ne
  have hin := interior_mono (in_domain b v i) hx
  refine ⟨x,⟨hg,hin⟩,ho,Atlas.count_single (interior_subset hx) ?_ S⟩
  intro j hj he
  exact hj ((single b v hin ho).unique he (interior_subset hx))

/-- Two cells meet in a common face of both. At a boundary point of a solid that is not convex,
two nearby interior points need not be joined by a segment in the interior. Both points are first
moved towards the viewpoint by the same factor, and the moved points lie in one small ball. -/
theorem extreme (i j : I) : IsExtreme ℝ (body (a.v i)) (body (a.v i) ∩ body (a.v j)) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy p hp hseg
  let S : Set I := {k | x ∈ body (a.v k) ∧ y ∈ body (a.v k)}
  let g := fun F : Set Space => x ∈ F ∧ y ∈ F
  have pk : p ∈ K := in_domain b v i hp.1
  let G := a.guardSet p ∩ interior K
  have og : IsOpen G := (a.guard_open p).inter isOpen_interior
  obtain ⟨s,hsg,hs⟩ : ∃ s : ℝ, mix o p s ∈ a.guardSet p ∧ s ∈ Ioo (0:ℝ) 1 := by
    have c : Tendsto (mix o p) (𝓝[<] 1) (𝓝 p) := by
      have h := ((mix_cont o p).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
      rwa [mix_one] at h
    have h1 : ∀ᶠ s in 𝓝[<] (1:ℝ), mix o p s ∈ a.guardSet p :=
      c.eventually_mem ((a.guard_open p).mem_nhds (a.guard_mem p))
    have h2 : ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (zero_lt_one' ℝ)
    exact (h1.and h2).exists
  have move : Continuous (fun z : Space => mix o z s) := by
    unfold mix
    fun_prop
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp og _
    (show mix o p s ∈ G from ⟨hsg,shrink v pk hs.1.le hs.2⟩)
  let N := a.guardSet p ∩ (fun z : Space => mix o z s) ⁻¹' Metric.ball (mix o p s) r
  have on : IsOpen N := (a.guard_open p).inter (Metric.isOpen_ball.preimage move)
  have pn : p ∈ N := ⟨a.guard_mem p,Metric.mem_ball_self hr⟩
  obtain ⟨u,⟨⟨ug,um⟩,uk⟩,ou,eu⟩ := near_count b v S on pn hp.1
  obtain ⟨w,⟨⟨wg,wm⟩,wk⟩,ow,ew⟩ := near_count b v S on pn hp.2
  have radial {z : Space} (zg : z ∈ a.guardSet p) (zk : z ∈ interior K)
      (zm : mix o z s ∈ Metric.ball (mix o p s) r) : segment ℝ z (mix o z s) ⊆ G := by
    have on_ray : mix o z s ∈ segment ℝ o z := ⟨1-s,s,by linarith [hs.2],hs.1.le,by ring,rfl⟩
    exact subset_inter ((a.guard_convex p).segment_subset zg (ball zm).1)
      (((convex_segment o z).segment_subset (right_mem_segment ℝ o z) on_ray).trans
        (seg_in v zk))
  have path : w ∈ connectedComponentIn G u := by
    have p1 : IsPreconnected (segment ℝ u (mix o u s) ∪ segment ℝ (mix o u s) (mix o w s)) :=
      IsPreconnected.union (mix o u s) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
        (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
    have p2 : IsPreconnected (segment ℝ u (mix o u s) ∪ segment ℝ (mix o u s) (mix o w s) ∪
        segment ℝ w (mix o w s)) :=
      IsPreconnected.union (mix o w s) (.inr (right_mem_segment ℝ _ _))
        (right_mem_segment ℝ _ _) p1 (convex_segment _ _).isPreconnected
    exact p2.subset_connectedComponentIn (.inl (.inl (left_mem_segment ℝ _ _)))
      (union_subset (union_subset (radial ug uk um)
        (((ball_cv _ _).segment_subset um wm).trans ball)) (radial wg wk wm))
      (.inr (left_mem_segment ℝ _ _))
  have eq : a.count S u = a.count S w := by
    refine link og ?_ ⟨ug,uk⟩ path ou ow
    intro z ρ sub m hm t ht om ot gen
    apply sub_eq_zero.mp
    refine (a.change om ot gen g S ?_).trans (b.quiet _ _ _ ?_)
    · intro k sd hit
      obtain ⟨q,hq,hf⟩ := hit.within (ball_cv _ _) hm ht
      exact Trace.Ready.carrier hseg (sub hq).1 k sd hf
    · intro e
      obtain ⟨q,hq,he⟩ := e.within (ball_cv _ _) hm ht
      exact he.2 (sub hq).2
  have hi : i ∈ S := ⟨hx,hy⟩
  by_cases hj : j ∈ S
  · exact ⟨hx,hj.1⟩
  rw [eu,ew,bit_yes hi,bit_no hj] at eq
  contradiction
end

/-- **A trace closes to a mesh on a star-shaped solid.** This is `mesh_of_trace` with `View` in
place of convexity: the solid is compact, the viewpoint is interior, and the segment from the
viewpoint to a boundary point meets the boundary only at its end. -/
theorem mesh_of_view (t : Trace a K) (v : View K o) : Mesh a.v K :=
  ⟨cover t v,fun i => (a.frame i).full,fun i => (a.frame i).injective,
   fun i => (a.frame i).extremes,fun i => (a.frame i).all_faces,
   fun i _ hp => (a.frame i).trace hp,fun _ _ ne => disjoint t v ne,
   fun i j => cut_extreme (a.frame i) ((convex_convexHull _ _).inter
     (convex_convexHull _ _)) (extreme t v i j)⟩

end
end HexMesh.Cone.General

#print axioms HexMesh.Cone.General.mesh_of_view
