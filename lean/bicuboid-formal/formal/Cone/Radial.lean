import Cone.Star

namespace HexMesh.Cone
noncomputable section
open Set Filter Topology

def tent (o : Space) (F : Set Space) := convexHull ℝ (insert o F)

def along (o : Space) (F : Set Space) :=
  {x | ∃ y ∈ F, ∃ t ∈ Icc (0:ℝ) 1, mix o y t = x}

variable {o x y z : Space} {Ω F G : Set Space}

lemma along_cv (h : Convex ℝ F) : Convex ℝ (along o F) := by
  rintro _ ⟨y,hy,s,⟨hs,hs'⟩,rfl⟩ _ ⟨z,hz,t,⟨ht,ht'⟩,rfl⟩ a b ha hb hab
  let r := a*s+b*t
  have lo : 0 ≤ r := add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht)
  have hi : r ≤ 1 := by unfold r; nlinarith
  rcases eq_or_lt_of_le lo with eq|pos
  · have h₁ : a*s = 0 := by unfold r at eq; nlinarith
    have h₂ : b*t = 0 := by unfold r at eq; nlinarith
    refine ⟨y,hy,0,⟨le_rfl,zero_le_one⟩,?_⟩
    funext i
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination - (o i) * hab + (o i - y i) * h₁ + (o i - z i) * h₂
  · have sum : a*s/r + b*t/r = 1 := by rw [← add_div]; exact div_self pos.ne'
    refine ⟨_,h hy hz (div_nonneg (mul_nonneg ha hs) lo)
      (div_nonneg (mul_nonneg hb ht) lo) sum,r,⟨lo,hi⟩,?_⟩
    rw [mix,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
    funext i
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold r
    linear_combination - (o i) * hab

lemma mem_tent (cv : Convex ℝ F) (ne : F.Nonempty) :
    x ∈ tent o F ↔ ∃ y ∈ F, ∃ t ∈ Icc (0:ℝ) 1, mix o y t = x := by
  constructor
  · intro h
    suffices insert o F ⊆ along o F from convexHull_min this (along_cv cv) h
    rintro x (e|hx)
    · obtain ⟨w,hw⟩ := ne
      exact ⟨w,hw,0,⟨le_rfl,zero_le_one⟩,by simpa [mix] using e.symm⟩
    · exact ⟨x,hx,1,⟨zero_le_one,le_rfl⟩,by simp [mix]⟩
  · rintro ⟨y,hy,t,ht,rfl⟩
    apply (convex_convexHull ℝ (insert o F)).segment_subset
      (subset_convexHull _ _ (mem_insert _ _)) (subset_convexHull _ _ (mem_insert_of_mem o hy))
    rw [segment_eq_image]
    exact ⟨t,ht,rfl⟩

lemma View.subset (h : View Ω o) (hf : F ⊆ frontier Ω) (cv : Convex ℝ F) (ne : F.Nonempty) :
    tent o F ⊆ Ω := by
  intro x hx
  obtain ⟨y,hy,t,⟨ht,ht'⟩,rfl⟩ := (mem_tent cv ne).mp hx
  rcases lt_or_eq_of_le ht' with lt|rfl
  · exact interior_subset (h.see y (hf hy) t ⟨ht,lt⟩)
  · simpa [mix] using h.compact.isClosed.frontier_subset (hf hy)

lemma View.intersection (h : View Ω o) (hf : F ⊆ frontier Ω) (hg : G ⊆ frontier Ω)
    (cf : Convex ℝ F) (cg : Convex ℝ G) (nf : F.Nonempty) (ng : G.Nonempty)
    (hx : x ∈ tent o F) (hy : x ∈ tent o G) :
    x = o ∨ ∃ y ∈ F ∩ G, ∃ t ∈ Ioc (0:ℝ) 1, mix o y t = x := by
  by_cases e : x = o
  · exact .inl e
  right
  obtain ⟨y,fy,s,⟨hs,hs'⟩,ex⟩ := (mem_tent cf nf).mp hx
  obtain ⟨z,gz,t,⟨ht,_⟩,ez⟩ := (mem_tent cg ng).mp hy
  have sp : 0 < s := hs.lt_of_ne (by rintro rfl; exact e (by simpa [mix] using ex.symm))
  have tp : 0 < t := ht.lt_of_ne (by rintro rfl; exact e (by simpa [mix] using ez.symm))
  obtain rfl := h.unique (hf fy) (hg gz) sp tp (ex.trans ez.symm)
  exact ⟨y,⟨fy,gz⟩,s,⟨sp,hs'⟩,ex⟩

lemma short_step {V : Set Space} (ho : IsOpen V) {p : Space} (hp : p ∈ V) (q : Space) :
    ∃ t ∈ Ioo (0:ℝ) 1, mix p q t ∈ V := by
  have he := (mix_cont p q).tendsto 0
  rw [show mix p q 0 = p by simp [mix]] at he
  have ht : Tendsto (mix p q) (𝓝[>] (0:ℝ)) (𝓝 p) := tendsto_nhdsWithin_of_tendsto_nhds he
  have le : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,t0,t1,e⟩ := (eventually_mem_nhdsWithin.and (le.and (ht.eventually (ho.mem_nhds hp)))).exists
  exact ⟨t,⟨t0,t1⟩,e⟩

lemma View.end_mem (h : View Ω o) (hg : G ⊆ frontier Ω) (cg : Convex ℝ G)
    (ng : G.Nonempty) (hy : y ∈ frontier Ω) {s : ℝ} (sp : 0 < s)
    (hx : mix o y s ∈ tent o G) : y ∈ G := by
  obtain ⟨z,gz,t,⟨ht,_⟩,e⟩ := (mem_tent cg ng).mp hx
  have tp : 0 < t := ht.lt_of_ne (by rintro rfl; exact h.no_zero hy sp (by simpa [mix] using e.symm))
  rwa [h.unique hy (hg gz) sp tp e.symm]

theorem View.disjoint (h : View Ω o) (hf : F ⊆ frontier Ω) (hg : G ⊆ frontier Ω)
    (cf : Convex ℝ F) (cg : Convex ℝ G) (ng : G.Nonempty)
    (ext : IsExtreme ℝ F (F ∩ G)) (proper : ∃ q ∈ F, q ∉ G) :
    Disjoint (tent o F) (interior (tent o G)) := by
  obtain ⟨q,hq,hq'⟩ := proper
  rw [disjoint_left]
  intro x hx hi
  obtain ⟨y,hy,s,⟨hs,_⟩,rfl⟩ := (mem_tent cf ⟨q,hq⟩).mp hx
  rcases hs.eq_or_lt with rfl|sp
  · simp [mix] at hi
    obtain ⟨t,⟨tp,_⟩,ht⟩ := short_step isOpen_interior hi q
    exact hq' (h.end_mem hg cg ng (hf hq) tp (interior_subset ht))
  · obtain ⟨t,⟨tp,tl⟩,ht⟩ := short_step isOpen_interior hi (mix o q s)
    have hq'' : mix y q t ∈ F := cf hy hq (sub_nonneg.mpr tl.le) tp.le (by ring)
    have e : mix (mix o y s) (mix o q s) t = mix o (mix y q t) s := by
      funext i; simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [e] at ht
    have gr := h.end_mem hg cg ng (hf hq'') sp (interior_subset ht)
    exact hq' (ext.right_mem_of_mem_openSegment hy hq ⟨hq'',gr⟩
      ⟨1-t,t,sub_pos.mpr tl,tp,by ring,rfl⟩).2

end
end HexMesh.Cone
