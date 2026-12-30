import Cone.Outer

/-! Rays from an interior viewpoint. No polytope subdivision is assumed. -/
namespace HexMesh.Cone
noncomputable section
open Set Filter Topology

structure View (Ω : Set Space) (o : Space) : Prop where
  compact : IsCompact Ω
  center : o ∈ interior Ω
  see : ∀ y ∈ frontier Ω, ∀ t ∈ Ico (0:ℝ) 1, mix o y t ∈ interior Ω

variable {Ω U V : Set Space} {o x y z : Space} {s t : ℝ}

theorem View.of_convex (k : IsCompact Ω) (c : Convex ℝ Ω) (h : o ∈ interior Ω) :
    View Ω o := by
  refine ⟨k,h,?_⟩
  rintro y hy t ⟨ht,ht'⟩
  exact c.combo_interior_self_mem_interior h (k.isClosed.frontier_subset hy)
    (sub_pos.mpr ht') ht (by ring)

theorem View.of_union (ku : IsCompact U) (cu : Convex ℝ U) (hu : o ∈ interior U)
    (kv : IsCompact V) (cv : Convex ℝ V) (hv : o ∈ interior V) : View (U ∪ V) o := by
  refine ⟨ku.union kv,interior_mono subset_union_left hu,?_⟩
  rintro y hy t ⟨ht,ht'⟩
  rcases (ku.union kv).isClosed.frontier_subset hy with hu'|hv'
  · exact interior_mono subset_union_left <|
      cu.combo_interior_self_mem_interior hu hu' (sub_pos.mpr ht') ht (by ring)
  · exact interior_mono subset_union_right <|
      cv.combo_interior_self_mem_interior hv hv' (sub_pos.mpr ht') ht (by ring)

lemma mix_cont (a b : Space) : Continuous (mix a b) :=
  (continuous_const.sub continuous_id').smul continuous_const |>.add
    (continuous_id'.smul continuous_const)

lemma mix_sub_left (a b : Space) (s : ℝ) : mix a b s - a = s • (b - a) := by
  rw [mix,sub_smul,one_smul,smul_sub]
  abel

lemma mix_rescale (e : mix o y s = mix o z t) (ht : 0 < t) :
    z = mix o y (s/t) := by
  apply sub_left_injective (b:=o)
  change z - o = mix o y (s/t) - o
  rw [mix_sub_left,div_eq_inv_mul,mul_smul,← mix_sub_left,e,mix_sub_left,
    inv_smul_smul₀ ht.ne']

lemma View.no_zero (h : View Ω o) (hy : y ∈ frontier Ω) (hs : 0 < s) :
    mix o y s ≠ o := by
  intro e
  have he : o = mix o y s := e.symm
  have h0 := mix_rescale (o:=o) (y:=o) (z:=y) (s:=0) (by simpa [mix] using he) hs
  have k : y = o := by simpa [mix] using h0
  exact hy.2 (k.symm ▸ h.center)

lemma View.unique (h : View Ω o) (hy : y ∈ frontier Ω) (hz : z ∈ frontier Ω)
    (hs : 0 < s) (ht : 0 < t) (e : mix o y s = mix o z t) : y = z := by
  rcases lt_trichotomy s t with lt|eq|gt
  · have hh := h.see y hy (s/t) ⟨(div_pos hs ht).le,(div_lt_one ht).mpr lt⟩
    rw [← mix_rescale e ht] at hh
    exact (hz.2 hh).elim
  · subst t
    simpa [div_self hs.ne',mix] using (mix_rescale e hs).symm
  · have hh := h.see z hz (t/s) ⟨(div_pos ht hs).le,(div_lt_one hs).mpr gt⟩
    rw [← mix_rescale e.symm hs] at hh
    exact (hy.2 hh).elim

theorem bounded_ray (h : IsCompact Ω) (hx : x ∈ Ω) (ne : x ≠ o) :
    ∃ y ∈ frontier Ω, ∃ t ∈ Ioc (0:ℝ) 1, mix o y t = x := by
  let R := mix o x '' Ici (1:ℝ)
  have he : (R ∩ frontier Ω).Nonempty := by
    by_contra hn
    have sub : R ⊆ interior Ω ∪ Ωᶜ := by
      intro y hy
      by_cases hm : y ∈ Ω
      · exact .inl (by by_contra hi; exact hn ⟨y,hy,subset_closure hm,hi⟩)
      · exact .inr hm
    have hr : IsPreconnected R := isPreconnected_Ici.image _ (mix_cont o x).continuousOn
    have hi : (R ∩ interior Ω).Nonempty := by
      have xx : x ∈ R := ⟨1,mem_Ici.mpr le_rfl,by simp [mix]⟩
      exact ⟨x,xx,(sub xx).resolve_right (not_not.mpr hx)⟩
    have hu : (R ∩ Ωᶜ).Nonempty := by
      obtain ⟨r,hr'⟩ := h.isBounded.subset_closedBall o
      have hd : 0 < ‖x-o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
      have hn' : 0 ≤ r := (dist_nonneg.trans (Metric.mem_closedBall.mp (hr' hx)))
      let t := 1 + r / ‖x-o‖
      have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg hn' hd.le)
      refine ⟨mix o x t, ⟨t,ht,rfl⟩,?_⟩
      intro hm
      have he' := Metric.mem_closedBall.mp (hr' hm)
      rw [dist_eq_norm,mix_sub_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans_le ht)] at he'
      dsimp [t] at he'
      rw [add_mul,one_mul,div_mul_cancel₀ _ hd.ne'] at he'
      linarith
    obtain ⟨y,_,hy,hy'⟩ := hr (interior Ω) Ωᶜ isOpen_interior
      h.isClosed.isOpen_compl sub hi hu
    exact hy' (interior_subset hy)
  obtain ⟨y,⟨t,ht,rfl⟩,hy⟩ := he
  change 1 ≤ t at ht
  have tp := zero_lt_one.trans_le ht
  refine ⟨_,hy,1/t,⟨one_div_pos.mpr tp,(div_le_one tp).mpr ht⟩,?_⟩
  exact (mix_rescale (o:=o) (y:=mix o x t) (s:=1) (by simp [mix]) tp).symm

theorem View.extend (h : View Ω o) (hx : x ∈ Ω) (ne : x ≠ o) :
    ∃ y ∈ frontier Ω, ∃ t ∈ Ioc (0:ℝ) 1, mix o y t = x :=
  bounded_ray h.compact hx ne

end
end HexMesh.Cone
