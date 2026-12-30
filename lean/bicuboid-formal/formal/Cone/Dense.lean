import Cone.Transport
namespace HexMesh.Cone
noncomputable section
open Filter Topology Set
open scoped Classical

/-- A point avoiding finitely many proper affine zero sets can be chosen
    within any nonempty open set. -/
lemma avoid_one (g : Form) (hg : ∃ v, val g v ≠ 0) (U : Set Space) (ho : IsOpen U)
    (h : U.Nonempty) : ∃ z ∈ U, val g z ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  by_cases e : val g x = 0
  · obtain ⟨y,hy⟩ := hg
    have ht : Tendsto (mix x y) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have hc : Continuous (mix x y) :=
        (continuous_const.sub continuous_id').smul continuous_const |>.add
          (continuous_id'.smul continuous_const)
      have hc' := hc.tendsto 0
      rw [show mix x y 0 = x by simp [mix]] at hc'
      exact tendsto_nhdsWithin_of_tendsto_nhds hc'
    obtain ⟨t,hp,hu⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (ho.mem_nhds hx))).exists
    refine ⟨mix x y t,hu,?_⟩
    rw [val_mix_pt,e,mul_zero,zero_add]
    exact mul_ne_zero (ne_of_gt (show 0 < t from hp)) hy
  exact ⟨x,hx,e⟩

lemma avoid_many {J : Type} [Fintype J] (g : J → Form) (hg : ∀ i, ∃ v, val (g i) v ≠ 0)
    (U : Set Space) (ho : IsOpen U) (h : U.Nonempty) : ∃ z ∈ U, ∀ i, val (g i) z ≠ 0 := by
  suffices ∀ F : Finset J, ∃ z ∈ U, ∀ i ∈ F, val (g i) z ≠ 0 by
    obtain ⟨z,hz,he⟩ := this Finset.univ
    exact ⟨z,hz,fun i => he i (Finset.mem_univ i)⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,by simp⟩
  | @insert i F hi ih =>
    let T := ⋂ j : F, {z | val (g j.val) z ≠ 0}
    have op : IsOpen T :=
      isOpen_iInter_of_finite (fun j => isOpen_ne_fun (val_cont _) continuous_const)
    obtain ⟨y,hy,he⟩ := ih
    have hy' : y ∈ T := mem_iInter.mpr fun j => he _ j.property
    obtain ⟨z,⟨hz,ht⟩,hne⟩ := avoid_one (g i) (hg i) _ (ho.inter op) ⟨y,hy,hy'⟩
    refine ⟨z,hz,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hne
    · exact mem_iInter.mp ht ⟨j,hj⟩

lemma separating_corner (s t : Side) (h : s ≠ t) : ∃ c, OnSide c s ∧ ¬OnSide c t := by
  have e : ∀ s t : Side, s ≠ t → ∃ c, OnSide c s ∧ ¬OnSide c t := by decide +kernel
  exact e _ _ h

namespace Atlas
variable {I : Type} [Fintype I] (a : Atlas I)

lemma off_open : IsOpen {x | a.Off x} := by
  have e : {x | a.Off x} = ⋂ p : I × Side, {x | val (inward (a.f p.1) p.2) x ≠ 0} := by
    ext x; simp [Off]
  rw [e]
  exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (val_cont _) continuous_const

lemma choose_off (U : Set Space) (ho : IsOpen U) (h : U.Nonempty) : ∃ x ∈ U, a.Off x := by
  let g (p : I × Side) := inward (a.f p.1) p.2
  have hw (p : I × Side) : ∃ v, val (g p) v ≠ 0 := by
    obtain ⟨v,hv⟩ := (a.frame p.1).full
    exact ⟨v, ((a.frame p.1).interior_iff v |>.mp hv p.2).ne'⟩
  obtain ⟨x,hx,hh⟩ := avoid_many g hw U ho h
  exact ⟨x,hx,fun i s => hh (i,s)⟩

variable {a} {x y : Space} {U : Set Space}
lemma generic_open (x : Space) : IsOpen {y | a.Generic x y} := by
  let J := I × {p : Side × Side // p.1 ≠ p.2}
  let g (i : I) (s t : Side) := linearMix (val (inward (a.f i) s) x) (-val (inward (a.f i) t) x)
    (inward (a.f i) t) (inward (a.f i) s)
  have e : {y | a.Generic x y} = ⋂ p : J, {y | val (g p.1 p.2.val.1 p.2.val.2) y ≠ 0} := by
    ext y
    rw [Set.mem_setOf,Set.mem_iInter]
    constructor
    · intro ok p
      simp only [Set.mem_setOf_eq,g,val_mix,neg_mul,← sub_eq_add_neg,ne_eq,sub_eq_zero]
      exact ok p.1 _ _ p.2.property
    · intro ok i s t ne
      have hx := ok (i,⟨(s,t),ne⟩)
      simpa only [Set.mem_setOf_eq,g,val_mix,neg_mul,← sub_eq_add_neg,ne_eq,sub_eq_zero] using hx
  rw [e]
  exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (val_cont _) continuous_const

lemma choose_generic (ox : a.Off x) (ho : IsOpen U) (h : U.Nonempty) :
    ∃ z ∈ U, a.Generic x z := by
  let J := I × {p : Side × Side // p.1 ≠ p.2}
  let g (p : J) :=
    let s := inward (a.f p.1) p.2.val.1
    let t := inward (a.f p.1) p.2.val.2
    linearMix (val s x) (-val t x) t s
  have hw (p : J) : ∃ v, val (g p) v ≠ 0 := by
    rcases p with ⟨i,⟨⟨s,t⟩,ne⟩⟩
    obtain ⟨c,hc,ht⟩ := separating_corner s t ne
    have ec := ((a.frame i).side c s).2.mpr hc
    have et := mt ((a.frame i).side c t).2.mp ht
    refine ⟨a.v i c,?_⟩
    simp only [g,val_mix,ec,mul_zero,add_zero]
    exact mul_ne_zero (ox i s) et
  obtain ⟨z,hz,hh⟩ := avoid_many g hw U ho h
  refine ⟨z,hz,fun i s t ne => ?_⟩
  have e := hh (i,⟨(s,t),ne⟩)
  simpa only [g,val_mix,neg_mul,← sub_eq_add_neg,ne_eq,sub_eq_zero] using e

lemma same_count {S : Set I} (h : a.Sealed U S) (cv : Convex ℝ U) (ho : IsOpen U)
    (hx : x ∈ U) (hy : y ∈ U) (ox : a.Off x) (oy : a.Off y) :
    a.count S x = a.count S y := by
  obtain ⟨u,hu,gu⟩ := choose_generic ox ho ⟨x,hx⟩
  have h1 := ho.inter (generic_open (a:=a) x)
  obtain ⟨v,hv,gv⟩ := choose_generic oy h1 ⟨u,hu,gu⟩
  have h2 := h1.inter (generic_open (a:=a) y)
  obtain ⟨w,⟨⟨hw,gx⟩,gy⟩,ow⟩ := a.choose_off _ h2 ⟨v,hv,gv⟩
  exact (transport h cv hx hw ox ow gx).trans (transport h cv hy hw oy ow gy).symm

end Atlas
end
end HexMesh.Cone
