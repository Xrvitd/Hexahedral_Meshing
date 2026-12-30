import Cone.FluxMesh

namespace HexMesh.Cone
noncomputable section
open Set
open scoped Classical

/-- A weighted identity for all tests pins the degree to one. -/
structure Envelope {I J : Type} [Fintype I] [Fintype J]
    (a : Atlas I) (K : Set Space) (F : J → Set Space) where
  skin : frontier K = ⋃ j, F j
  closed : ∀ j, IsClosed (F j)
  convex : ∀ j, Convex ℝ (F j)
  extreme : ∀ i j, i ≠ j → IsExtreme ℝ (F i) (F i ∩ F j)
  proper : ∀ i j, i ≠ j → ∃ x ∈ F i, x ∉ F j
  filled : ∀ i, (F i).Nonempty
  charge : Space → J → ℤ
  unit : ∀ x j, charge x j ≤ 1
  seen : ∀ j, ∃ x, charge x j ≠ 0
  balance : ∀ e, current a.v a.f e = ∑ j, e.w (F j) * charge e.eye j

namespace Envelope
variable {I J : Type} [Fintype I] [Fintype J] {a : Atlas I} {K : Set Space} {F : J → Set Space}
  (b : Envelope a K F)
include b

lemma unique (i : J) : ∃ p ∈ F i, ∀ j, i ≠ j → p ∉ F j := by
  suffices ∀ t : Finset J, ∃ p ∈ F i, ∀ j ∈ t, i ≠ j → p ∉ F j from by
    obtain ⟨p,hp,h⟩ := this Finset.univ
    exact ⟨p,hp,fun j => h _ (Finset.mem_univ j)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := b.filled i
    exact ⟨p,hp,by simp⟩
  | @insert j t _ ih =>
    obtain ⟨p,hp,h⟩ := ih
    by_cases he : i = j
    · refine ⟨p,hp,fun k hk ne => h k ?_ ne⟩
      exact (Finset.mem_insert.mp hk).resolve_left (fun e => ne (he.trans e.symm))
    obtain ⟨q,hq,qn⟩ := b.proper _ _ he
    have hs : mix p q (1/2) ∈ openSegment ℝ p q :=
      ⟨1-1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hm : mix p q (1/2) ∈ F i :=
      b.convex i hp hq (by norm_num : (0:ℝ) ≤ 1-1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine ⟨_,hm,?_⟩
    intro k hk ne hit
    rcases Finset.mem_insert.mp hk with rfl|ht
    · exact qn ((b.extreme _ _ ne).left_mem_of_mem_openSegment hq hp ⟨hm,hit⟩
        (by rwa [openSegment_symm])).2
    exact h _ ht ne ((b.extreme _ _ ne).left_mem_of_mem_openSegment hp hq ⟨hm,hit⟩ hs).2

lemma full (i : J) : ∃ j s, sector (a.v j) s = F i := by
  obtain ⟨x,hx⟩ := b.seen i
  let e : Test := ⟨x,fun T => bit (T = F i)⟩
  have eq := b.balance e
  rw [Finset.sum_eq_single i] at eq
  · by_contra! no
    have z : current a.v a.f e = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro s _
      simp [Test.wall,e,bit,no j s]
    rw [z] at eq; simp [e,bit,hx.symm] at eq
  · intro k _ h
    obtain ⟨p,hin,hout⟩ := b.proper k i h
    have ne : F k ≠ F i := fun e => hout (e ▸ hin)
    simp [e,bit,ne]
  · simp

lemma trace (i : J) : Trace a K where
  quiet := by
    intro x y g hn
    rw [b.balance]
    apply Finset.sum_eq_zero
    intro j _
    have nt : ¬Hits (F j) x y := by
      rintro ⟨r,hr,hf⟩
      exact hn ⟨r,hr,by rw [b.skin]; exact mem_iUnion.mpr ⟨j,hf⟩⟩
    simp [Atlas.shot,bit,nt]
  one := by
    obtain ⟨p,hp,hn⟩ := b.unique i
    obtain ⟨j,s,he⟩ := b.full i
    have hs : p ∈ a.support :=
      mem_iUnion.mpr ⟨j,Proj.psub _ _ (show p ∈ sector (a.v j) s by rwa [he])⟩
    let T := ⋃ k : {k // i ≠ k}, F k.val
    have op : IsOpen Tᶜ := (isClosed_iUnion_of_finite (fun k : {k // i ≠ k} => b.closed k.val)).isOpen_compl
    have ht : p ∈ Tᶜ := by
      intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact hn _ k.property hk
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op p ht
    refine ⟨p,hs,by rw [b.skin]; exact mem_iUnion.mpr ⟨i,hp⟩,_,Metric.ball_mem_nhds p hr,?_⟩
    intro x hx y hy
    rw [b.balance,Finset.sum_eq_single i]
    · change bit (True ∧ Hits (F i) x y) * b.charge x i ≤ 1
      unfold bit
      split
      · simpa using b.unit x i
      · simp
    · intro k _ h
      have nt : ¬ Hits (F k) x y := by
        intro z
        obtain ⟨u,hu,hf⟩ := z.within (ball_cv _ _) hx hy
        exact sub hu (mem_iUnion.mpr ⟨⟨k,h.symm⟩,hf⟩)
      simp [Atlas.shot,bit,nt]
    · simp
end Envelope
end
end HexMesh.Cone
