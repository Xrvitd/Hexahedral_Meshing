import Cone.Dense
import Cone.Place

namespace HexMesh.Cone
noncomputable section
open Set
open scoped Classical

variable {I : Type} {a : Atlas I}

structure Fills (a : Atlas I) (K : Set Space) : Prop where
  convex : Convex ℝ K
  contained : ∀ i, body (a.v i) ⊆ K
  closed : a.Sealed (interior K) univ
  pinned : ∃ i x, x ∈ interior (body (a.v i)) ∧ ∀ j, j ≠ i → x ∉ body (a.v j)

namespace Table
variable (d : Table) (u : Args) (g : Guide)
def domain : Set Space := {x | ∀ k : Fin g.m, 0 ≤ val (u.form (d.plane k.val)) x}

lemma domain_convex : Convex ℝ (d.domain u g) := by
  intro x hx y hy s t hs ht e k
  rw [val_blend _ _ _ _ _ e]
  exact add_nonneg (mul_nonneg hs (hx k)) (mul_nonneg ht (hy k))

variable {d g}
lemma contained (h : d.Placed g) (i : d.Id) : body (d.ptsAt u i) ⊆ d.domain u g := by
  apply convexHull_min _ (d.domain_convex u g)
  rintro _ ⟨c,rfl⟩ k
  let j : Fin g.n := ⟨(d.box i).atCorner c,(h.2.2 i).1 c⟩
  have e := h.2.1 j
  have hw := u.positive e.1
  change 0 ≤ val _ (u.point (d.pts j.val))
  rw [u.atPoint _ _ hw]
  exact div_nonneg (u.nonneg (e.2 k)) hw.le

lemma unpaired (p : d.Placed g) (h : d.Valid) (i : d.Id) (s : Side)
    (hn : d.neighbor i s = none) :
    ∃ k : Fin g.m, inward (d.formAt u i) s = u.form (d.plane k.val) := by
  have e := (h.1 i).2 s
  unfold seam at e
  dsimp only at e
  unfold neighbor at hn
  split at hn
  case isTrue => contradiction
  case isFalse h0 =>
    rw [if_neg h0] at e
    let j : Fin d.b := ⟨(d.p i s).other-d.n,by have hl := e.1; omega⟩
    have b := p.1.2.2.2.2 j
    have hh : d.skin j.val = _ := e.2.2
    rw [hh] at b
    exact ⟨⟨(d.p i s).id,b⟩,by rw [inward_eq];simp [w,e.2.1]⟩

lemma covers (h : d.Valid) (p : d.Placed g) : Fills (d.atlas u h) (d.domain u g) where
  convex := d.domain_convex u g
  contained := contained u p
  closed := by
    intro i _ s z hz he
    change z ∈ part (d.ptsAt u i) _ at he
    rw [← (frame u h i).side_eq s] at he
    change ∃ j ∈ (univ : Set d.Id), ∃ t, d.neighbor i s = some (j,t)
    cases hn : d.neighbor i s with
    | some r => exact ⟨r.1,mem_univ _,r.2,rfl⟩
    | none =>
      obtain ⟨k,eq⟩ := unpaired u p h i s hn
      have hn' : ∀ x ∈ d.domain u g, 0 ≤ val (u.form (d.plane k.val)) x := fun _ h => h k
      have hw := u.positive p.1.2.2.1
      have hp : 0 < val (u.form (d.plane k.val)) (u.point g.sample) := by
        rw [u.atPoint _ _ hw]
        exact div_pos (u.positive (p.1.2.2.2.1 k)) hw
      have ht := positive_inside _ hz hn' hp
      rw [←eq] at ht
      exact False.elim (ht.ne' he.2)
  pinned := by
    let i : d.Id := ⟨g.i,p.1.1⟩
    refine ⟨i,u.point g.sample,?_,?_⟩
    · apply ((d.atlas u h).frame i).interior_iff _ |>.mpr
      intro s
      change 0 < val (inward (d.formAt u i) s) _
      have h0 := (p.2.2 i).2
      rw [if_pos (show i.val = g.i from rfl)] at h0
      have hw := u.positive p.1.2.2.1
      rw [inward_eq,u.atPoint _ _ hw]
      exact div_pos (u.positive (h0 s)) hw
    · intro j hj hm
      have h0 := (p.2.2 j).2
      rw [if_neg (show j.val ≠ g.i from fun e => hj (Fin.ext e))] at h0
      have hw := u.positive p.1.2.2.1
      cases he : g.witness j.val with
      | inl s =>
        rw [he] at h0
        have hn := (frame u h j).half hm s
        rw [inward_eq,u.atPoint _ _ hw] at hn
        have e := u.positive h0
        rw [Args.eval_neg] at e
        exact not_lt.mpr hn (div_neg_of_neg_of_pos (neg_pos.mp e) hw)
      | inr q =>
        rw [he] at h0
        have nn : ∀ x ∈ Set.range (d.ptsAt u j), 0 ≤ val (u.form q) x := by
          rintro _ ⟨c,rfl⟩
          have hp := u.positive ((h.1 j).1 c).1
          change 0 ≤ val (u.form q) (u.point (d.v j c))
          rw [u.atPoint _ _ hp]
          exact div_nonneg (u.nonneg (h0.2 c)) hp.le
        have hn := nonneg_hull nn hm
        rw [u.atPoint _ _ hw] at hn
        have e := u.positive h0.1
        rw [Args.eval_neg] at e
        exact not_lt.mpr hn (div_neg_of_neg_of_pos (neg_pos.mp e) hw)
end Table
end
end HexMesh.Cone
