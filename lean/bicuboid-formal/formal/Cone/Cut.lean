import Cone.Contact

namespace HexMesh.Cone
noncomputable section
open Set Filter Topology
open scoped Classical

variable {f : Walls} {v : Corner → Space} {F : Set Space}

def active (f : Walls) (x : Space) : Finset Side :=
  Finset.univ.filter fun s => val (inward f s) x = 0

lemma least_point (H : Frame f v) (hf : F ⊆ body v)
    (hc : Convex ℝ F) (ne : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, active f x ⊆ active f y := by
  have ex : ∃ n, ∃ x ∈ F, (active f x).card = n := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ex
  refine ⟨x,hx,fun y hy => ?_⟩
  let m := mix x y (1/2)
  have hm : m ∈ F := hc hx hy (by norm_num : (0:ℝ) ≤ 1-1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hle : (active f x).card ≤ (active f m).card := he ▸ Nat.find_min' ex ⟨m,hm,rfl⟩
  have a : active f m ⊆ active f x ∩ active f y := by
    intro s hs
    have ee := (Finset.mem_filter.mp hs).2
    rw [show m = _ from rfl, val_mix_pt] at ee
    have ax := H.half (hf hx) s
    have ay := H.half (hf hy) s
    simp only [Finset.mem_inter,active,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> linarith
  have eq := Finset.eq_of_subset_of_card_le (a.trans Finset.inter_subset_left) hle
  rw [←eq]
  exact a.trans Finset.inter_subset_right

lemma extend_segment (H : Frame f v) {x y : Space}
    (hx : x ∈ body v) (_hy : y ∈ body v) (h : active f x ⊆ active f y) :
    ∃ z ∈ body v, x ∈ openSegment ℝ y z := by
  let p (t : ℝ) := (1+t) • x + (-t) • y
  have eq (s : Side) (t : ℝ) :
      val (inward f s) (p t) = (1+t)*val (inward f s) x - t*val (inward f s) y := by
    rw [show p t = _ from rfl, val_blend _ _ _ _ _ (by ring)]
    ring
  have ok : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s, 0 ≤ val (inward f s) (p t) := by
    apply eventually_all.mpr
    intro s
    rcases (H.half hx s).eq_or_lt with he | he
    · have hy0 := h (show s ∈ active f x from Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩)
      have eh := (Finset.mem_filter.mp hy0).2
      filter_upwards with t
      simp [eq,←he,eh]
    · have cp : Continuous p :=
        (continuous_const.add continuous_id').smul continuous_const |>.add
          (continuous_id'.neg.smul continuous_const)
      have ht := (val_cont (inward f s) |>.comp cp).tendsto 0
      have hp : 0 < (val (inward f s) ∘ p) 0 := by simpa [p] using he
      have hu := ht.eventually (lt_mem_nhds hp)
      exact eventually_nhdsWithin_of_eventually_nhds (hu.mono fun _ h => le_of_lt h)
  obtain ⟨t,ht,hp⟩ := (eventually_mem_nhdsWithin.and ok).exists
  change 0 < t at ht
  refine ⟨p t,H.halfspaces.mpr hp,t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · field_simp
    ring
  · ext i
    simp [p,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

lemma sum_form (F : Finset Side) (f : Walls) :
    ∃ g : Form, ∀ y, val g y = ∑ s ∈ F, val (inward f s) y := by
  induction F using Finset.induction_on with
  | empty => exact ⟨⟨0,0,0,0⟩,fun y => by simp [val]⟩
  | @insert s t hs ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨linearMix 1 1 (inward f s) r,fun y => by rw [val_mix,hr,Finset.sum_insert hs];ring⟩

lemma cut_extreme (H : Frame f v) (hc : Convex ℝ F) (he : IsExtreme ℝ (body v) F) :
    Cut (body v) F := by
  by_cases ne : F.Nonempty
  · obtain ⟨x,hx,least⟩ := least_point H he.subset hc ne
    obtain ⟨g,hg⟩ := sum_form (active f x) f
    refine ⟨g,fun y hy => ?_,?_⟩
    · rw [hg];exact Finset.sum_nonneg fun s _ => H.half hy s
    · ext y
      simp only [Set.mem_setOf_eq,hg]
      constructor
      · rintro ⟨hy,eq⟩
        have ez := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => H.half hy s)).mp eq
        have le : active f x ⊆ active f y :=
          fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ez s hs⟩
        obtain ⟨z,hz,hopen⟩ := extend_segment H (he.subset hx) hy le
        exact he.left_mem_of_mem_openSegment hy hz hx hopen
      · intro hy
        exact ⟨he.subset hy,Finset.sum_eq_zero (fun s hs => (Finset.mem_filter.mp (least y hy hs)).2)⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    refine ⟨⟨0,0,0,1⟩,?_,?_⟩ <;> simp [val]

theorem Fills.conforming {I : Type} [Fintype I] {a : Atlas I} {K : Set Space} (h : Fills a K)
    (i j : I) : Cut (body (a.v i)) (body (a.v i) ∩ body (a.v j)) :=
  cut_extreme (a.frame i) ((convex_convexHull _ _).inter (convex_convexHull _ _)) (h.extreme i j)
end
end HexMesh.Cone
