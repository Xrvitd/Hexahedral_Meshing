import Cone.Order
import Cone.Star

/-!
Evaluate the oriented walls with an arbitrary integer weight on *geometric*
quadrilaterals. This lets us localize both the ordinary coverage count and the
count of the cells carrying an open segment. No global neighbour table is needed.
-/
namespace HexMesh.Cone
noncomputable section
open Set
open scoped Classical

structure Test where
  eye : Space
  w : Set Space → ℤ

def Test.quad (e : Test) (a b c d : Space) : ℤ :=
  e.w (convexHull ℝ ({a,b,c,d} : Set Space)) * sgn (vol (hom a) (hom b) (hom d) (hom e.eye))
def Test.wall (e : Test) (v : Corner → Space) (f : Walls) (s : Side) : ℤ :=
  e.w (sector v s) * sgn (val (inward f s) e.eye)

def current {I : Type} [Fintype I] (v : I → Corner → Space) (f : I → Walls) (e : Test) :=
  ∑ i, ∑ s : Side, e.wall (v i) (f i) s

namespace Atlas
variable {I : Type} [Fintype I] (a : Atlas I)

def shot (x y : Space) (g : Set Space → Prop) : Test :=
  ⟨x, fun T => bit (g T ∧ Hits T x y)⟩

omit [Fintype I] in
lemma single {i : I} {s : Side} {x y : Space}
    (ox : a.Off x) (oy : a.Off y) (g : Set Space → Prop) (S : Set I)
    (loc : Hits (sector (a.v i) s) x y → (g (sector (a.v i) s) ↔ i ∈ S)) :
    (shot x y g).wall (a.v i) (a.f i) s =
      bit (a.out S x y (i,s)) - bit (a.out S y x (i,s)) := by
  let u := inward (a.f i) s
  have ex := ox i s
  have ey := oy i s
  by_cases hh : Hits (sector (a.v i) s) x y
  · obtain ⟨t,ht,hp⟩ := id hh
    have he : val u (mix x y t) = 0 := by
      unfold sector at hp
      rw [← (a.frame i).side_eq] at hp
      exact hp.2
    have h := cross_flip (g:=u) ⟨t,ht,he⟩ ex ey
    rw [eval_neg,neg_lt_zero] at h
    change (val (inward (a.f i) s) y < 0 ↔ _) at h
    unfold u at h
    have bh := hits_symm.mp hh
    rcases ex.lt_or_gt with hx|hx
    · simp [Test.wall,shot,out,Leaves,hh,bh,loc hh,h,sgn_neg hx,hx,not_lt.mpr hx.le,bit]
    · simp [Test.wall,shot,out,Leaves,hh,bh,loc hh,h,sgn_pos hx,hx,not_lt.mpr hx.le,bit]
  · have hn := mt hits_symm.mpr hh
    simp [Test.wall,shot,out,Leaves,hh,hn,bit]

lemma change {x y : Space} (ox : a.Off x) (oy : a.Off y) (gen : a.Generic x y)
    (g : Set Space → Prop) (S : Set I)
    (loc : ∀ i s, Hits (sector (a.v i) s) x y → (g (sector (a.v i) s) ↔ i ∈ S)) :
    a.count S x - a.count S y = current a.v a.f (shot x y g) := by
  have h : current a.v a.f (shot x y g) =
      (∑ p : I × Side, bit (a.out S x y p)) - (∑ p : I × Side, bit (a.out S y x p)) := by
    unfold current
    rw [←Finset.sum_sub_distrib,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s _ =>
      a.single ox oy g S (loc i s)))
  rw [h]
  have p := mass gen S
  have q := mass (a:=a) (x:=y) (y:=x) (fun i => transverse_rev (gen i)) S
  simp_rw [hits_symm (x:=y)] at q
  omega

lemma delta {x y : Space} (ox : a.Off x) (oy : a.Off y) (gen : a.Generic x y) :
    a.count univ x - a.count univ y = current a.v a.f (shot x y (fun _ => True)) :=
  a.change ox oy gen _ _ (fun _ _ _ => iff_of_true trivial (mem_univ _))

lemma link_count {S : Set I} {U : Set Space}
    (op : IsOpen U)
    (gl : ∀ x ∈ U, ∀ y ∈ U, a.Off x → a.Off y → a.Generic x y → a.count S x = a.count S y)
    {x y : Space} (hx : x ∈ U) (hy : y ∈ U) (ox : a.Off x) (oy : a.Off y) :
    a.count S x = a.count S y := by
  obtain ⟨u,hu,gu⟩ := choose_generic ox op ⟨x,hx⟩
  have h1 := op.inter (generic_open (a:=a) x)
  obtain ⟨v,hv,gv⟩ := choose_generic oy h1 ⟨u,hu,gu⟩
  have h2 := h1.inter (generic_open (a:=a) y)
  obtain ⟨w,⟨⟨hw,gx⟩,gy⟩,ow⟩ := a.choose_off _ h2 ⟨v,hv,gv⟩
  exact (gl _ hx _ hw ox ow gx).trans (gl _ hy _ hw oy ow gy).symm

def support := ⋃ i, body (a.v i)
lemma compact_support : IsCompact a.support :=
  isCompact_iUnion fun _ => (Set.finite_range _).isCompact_convexHull

lemma count_zero {x : Space} (hx : x ∉ a.support) : a.count univ x = 0 := by
  have h (i : I) : x ∉ body (a.v i) := fun e => hx (mem_iUnion.mpr ⟨i,e⟩)
  simp [count,h,bit]

lemma count_pos {x : Space} (hx : x ∈ a.support) : 0 < a.count univ x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact Finset.sum_pos' (fun _ _ => by unfold bit; split <;> omega)
    ⟨i,Finset.mem_univ _,by rw [bit_yes (And.intro (mem_univ _) hi)]; omega⟩

end Atlas

lemma Hits.within {T U : Set Space} {x y : Space} (h : Hits T x y)
    (cv : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U) : (U ∩ T).Nonempty := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨_,cv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring),h⟩

variable {I : Type} [Fintype I] (a : Atlas I) (K : Set Space)
structure Trace : Prop where
  quiet : ∀ x y g, ¬Hits (frontier K) x y → current a.v a.f (Atlas.shot x y g) = 0
  one : ∃ p ∈ a.support, p ∈ frontier K ∧ ∃ U ∈ nhds p,
    ∀ x ∈ U, ∀ y ∈ U, current a.v a.f (Atlas.shot x y (fun _ => True)) ≤ 1
end
end HexMesh.Cone
