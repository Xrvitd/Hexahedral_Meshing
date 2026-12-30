import Cone.Chord
namespace HexMesh.Cone
noncomputable section
open scoped Classical

structure Atlas (I : Type) where
  v : I → Corner → Space
  f : I → Walls
  nbr : I → Side → Option (I × Side)
  frame : ∀ i, Frame (f i) (v i)
  paired : ∀ {i j s t}, nbr i s = some (j,t) →
    i ≠ j ∧ nbr j t = some (i,s) ∧ sector (v i) s = sector (v j) t ∧
    inward (f j) t = negRow (inward (f i) s)

def Table.atlas {d : Table} (u : Args) (h : d.Valid) : Atlas d.Id :=
  ⟨d.ptsAt u,d.formAt u,d.neighbor, Table.frame u h,Table.paired u h⟩

lemma transverse_rev {f : Walls} {x y : Space} (g : Transversal f x y) : Transversal f y x := by
  intro a b ne h
  apply g a b ne
  rw [mul_comm,mul_comm (val (inward f b) x)]
  exact h.symm

lemma cross_flip {g : Form} {x y : Space}
    (h : ∃ t ∈ Set.Icc (0:ℝ) 1, val g (mix x y t) = 0)
    (hx : val g x ≠ 0) (hy : val g y ≠ 0) : val g y < 0 ↔ val (negRow g) x < 0 := by
  obtain ⟨t,⟨ht,ht'⟩,e⟩ := h
  rw [val_mix_pt] at e
  rw [eval_neg,neg_lt_zero]
  have hp : 0 < t := lt_of_le_of_ne ht (by rintro rfl; simp [hx] at e)
  have hl : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht' (by rintro rfl; simp [hy] at e))
  constructor
  · intro h
    exact pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hp h] : 0 < (1-t)*val g x) hl.le
  · intro h
    by_contra! hn
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hl h) (mul_nonneg hp.le hn))) e

namespace Atlas
variable {I : Type} (a : Atlas I)
def move (p : I × Side) : I × Side := (a.nbr p.1 p.2).getD p
lemma invol : Function.Involutive a.move := by
  rintro ⟨i,s⟩
  cases h : a.nbr i s with
  | none => simp [move,h]
  | some p =>
    obtain ⟨j,t⟩ := p
    have eq := (a.paired h).2.1
    simp [move,h,eq]
def swap : Equiv.Perm (I × Side) := Function.Involutive.toPerm _ a.invol

def Off (x : Space) := ∀ i s, val (inward (a.f i) s) x ≠ 0
def Generic (x y : Space) := ∀ i, Transversal (a.f i) x y

/-- A subfamily has no exposed wall inside this open set. -/
def Sealed (U : Set Space) (S : Set I) : Prop :=
  ∀ i ∈ S, ∀ s, ∀ z ∈ U, z ∈ sector (a.v i) s →
  ∃ j ∈ S, ∃ t, a.nbr i s = some (j,t)

def out (S : Set I) (x y : Space) (p : I × Side) : Prop :=
  p.1 ∈ S ∧ Leaves (a.f p.1) (a.v p.1) x y p.2

variable {a} {U : Set Space} {S : Set I} {x y : Space}
lemma follow (h : a.Sealed U S) (cv : Convex ℝ U)
    (hx : x ∈ U) (hy : y ∈ U) (ox : a.Off x) (oy : a.Off y) (p : I × Side)
    (e : a.out S x y p) : a.out S y x (a.move p) := by
  rcases p with ⟨i,s⟩
  rcases e with ⟨hi,hs,he⟩
  obtain ⟨t,ht,hq⟩ := he
  have hu : mix x y t ∈ U := cv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  obtain ⟨j,hj,r,hr⟩ := h i hi s _ hu hq
  rw [show a.move (i,s) = (j,r) by simp [move,hr]]
  obtain ⟨_,_,eq,flip⟩ := a.paired hr
  refine ⟨hj,?_,hits_symm.mp ?_⟩
  · change val (inward (a.f j) r) x < 0
    rw [flip]
    apply (cross_flip _ (ox i s) (oy i s)).mp hs
    refine ⟨t,ht,?_⟩
    unfold sector at hq
    rw [← (a.frame i).side_eq] at hq
    exact hq.2
  · change Hits (sector (a.v j) r) x y
    rw [←eq]
    exact ⟨t,ht,hq⟩

variable [Fintype I]
def count (a : Atlas I) (S : Set I) (x : Space) : ℤ := ∑ i, bit (i ∈ S ∧ x ∈ body (a.v i))

lemma mass (g : a.Generic x y) (S : Set I) :
    a.count S y + (∑ p : I × Side, bit (a.out S x y p)) =
       ∑ i : I, bit (i ∈ S ∧ Hits (body (a.v i)) x y) := by
  rw [Fintype.sum_prod_type, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simpa only [out,hi,true_and,exits] using (leaves_count (a.frame i) (g i))
  · simp [hi,bit,out]

lemma transport (h : a.Sealed U S) (cv : Convex ℝ U)
    (hx : x ∈ U) (hy : y ∈ U) (ox : a.Off x) (oy : a.Off y) (g : a.Generic x y) :
    a.count S x = a.count S y := by
  have e (p : I × Side) : a.out S x y p ↔ a.out S y x (a.swap p) := by
    refine ⟨follow h cv hx hy ox oy p,fun he => ?_⟩
    have hh := follow h cv hy hx oy ox (a.move p) he
    rwa [a.invol p] at hh
  have sum_eq : (∑ p, bit (a.out S x y p)) = ∑ p, bit (a.out S y x p) := by
    conv_rhs => rw [← Equiv.sum_comp a.swap (fun p => bit (a.out S y x p))]
    apply Finset.sum_congr rfl
    exact fun p _ => congrArg bit (propext (e p))
  have m := mass (a:=a) (x:=y) (y:=x) (fun i => transverse_rev (g i)) S
  rw [← sum_eq] at m
  apply add_right_cancel (m.trans ((Finset.sum_congr rfl ?_).trans (mass g S).symm))
  intro i _
  rw [hits_symm (x:=y)]

end Atlas
end
end HexMesh.Cone
