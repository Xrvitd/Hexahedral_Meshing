import FaceLattice

/-!
A global certificate. One affine function per cell, one halfspace per prescribed
polygon, one entry per incidence of a cell with one of its six walls.
-/

namespace HexMesh
noncomputable section

variable {I B : Type}

def domain (g : B → Form) : Set Space := {x | ∀ k, 0 ≤ val (g k) x}

def coface (g : B → Form) (k : B) : Set Space := {x ∈ domain g | val (g k) x = 0}

def leastAt (u : I → Form) (i : I) (x : Space) : Prop := ∀ j, val (u i) x ≤ val (u j) x

def diff (u : I → Form) (i j : I) : Form := linearMix 1 (-1) (u j) (u i)

lemma eval_diff (u : I → Form) (i j : I) (x : Space) :
    val (diff u i j) x = val (u j) x - val (u i) x := by
  rw [diff,val_mix]; ring

def common (v : I → Corner → Space) (i j : I) (c : Corner) : Prop :=
  ∃ d, v i c = v j d

abbrev Link (I B : Type) := I → Side → B ⊕ (I × Side)

/-- Each exterior wall is a given boundary plane, each interior wall compares
the two incident affine functions. The labels on shared sides are reciprocal. -/
structure Certificate (g : B → Form) (u : I → Form) (f : I → Walls)
    (v : I → Corner → Space) (next : Link I B) (owner : B → I × Side) : Prop where
  frames : ∀ i, Frame (f i) (v i)
  inside : ∀ i c k, 0 ≤ val (g k) (v i c)
  bottom : ∀ i c, leastAt u i (v i c)
  strict : ∀ i j c, val (u i) (v i c) = val (u j) (v i c) → common v i j c
  distinct : ∀ i j, i ≠ j → ∃ c, val (u i) (v i c) < val (u j) (v i c)
  touch : ∀ i c k, val (g k) (v i c) = 0 → common v i (owner k).1 c
  external : ∀ k, next (owner k).1 (owner k).2 = .inl k
  prescribed : ∀ i s k, next i s = .inl k → owner k = (i,s) ∧ inward (f i) s = g k
  internal : ∀ i s j t, next i s = .inr (j,t) → i ≠ j ∧ next j t = .inr (i,s) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ x, val (inward (f i) s) x = a * (val (u j) x - val (u i) x)

variable {g : B → Form} {u : I → Form} {f : I → Walls}
  {v : I → Corner → Space} {next : Link I B} {owner : B → I × Side}
  {i j : I} {s t : Side} {k : B} {x : Space}

namespace Certificate

variable (H : Certificate g u f v next owner)

include H

theorem subset (hx : x ∈ body (v i)) : x ∈ domain g := by
  intro k
  refine nonneg_hull ?_ hx
  rintro _ ⟨c,rfl⟩
  exact H.inside i c k

theorem minimize (hx : x ∈ body (v i)) : leastAt u i x := by
  intro j
  rw [← sub_nonneg, ← eval_diff]
  refine nonneg_hull ?_ hx
  rintro _ ⟨c,rfl⟩
  rw [eval_diff]
  exact sub_nonneg.mpr (H.bottom i c j)

theorem belongs (hx : x ∈ domain g) (hm : leastAt u i x) : x ∈ body (v i) := by
  apply (H.frames i).halfspaces.mpr
  intro s
  cases e : next i s with
  | inl k =>
    rw [(H.prescribed _ _ _ e).2]
    exact hx k
  | inr p =>
    rcases p with ⟨j,t⟩
    obtain ⟨_,_,a,ha,he⟩ := H.internal i s j t e
    rw [he]
    exact mul_nonneg ha.le (sub_nonneg.mpr (hm j))

theorem exact_region (i : I) : body (v i) = {x ∈ domain g | leastAt u i x} := by
  ext x
  exact ⟨fun h => ⟨H.subset h,H.minimize h⟩,fun h => H.belongs h.1 h.2⟩

theorem cover [Fintype I] [Nonempty I] : domain g = ⋃ i, body (v i) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i,_,he⟩ := Finset.exists_min_image Finset.univ
      (fun i => val (u i) x) Finset.univ_nonempty
    exact ⟨i,H.belongs hx (fun j => he j (Finset.mem_univ _))⟩
  · rintro ⟨i,h⟩
    exact H.subset h

theorem common_iff (i j : I) (c : Corner) :
    val (diff u i j) (v i c) = 0 ↔ common v i j c := by
  rw [eval_diff,sub_eq_zero]
  constructor
  · exact fun h => H.strict i j c h.symm
  · rintro ⟨d,e⟩
    refine le_antisymm ?_ (H.bottom i c j)
    rw [e]
    exact H.bottom j d i

theorem exposed (i j : I) :
    {x ∈ body (v i) | val (diff u i j) x = 0} = body (v i) ∩ body (v j) := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    rw [eval_diff,sub_eq_zero] at he
    exact ⟨hx,H.belongs (H.subset hx) (by intro l; rw [he]; exact H.minimize hx l)⟩
  · rintro ⟨ha,hb⟩
    exact ⟨ha,by rw [eval_diff, sub_eq_zero]; exact le_antisymm (H.minimize hb i) (H.minimize ha j)⟩

theorem common_face (i j : I) :
    body (v i) ∩ body (v j) = part (v i) (common v i j) ∧ Subcube (common v i j) := by
  have hn (c : Corner) : 0 ≤ val (diff u i j) (v i c) := by
    rw [eval_diff]; exact sub_nonneg.mpr (H.bottom i c j)
  refine ⟨?_,((H.frames i).face_iff _).mp ⟨diff u i j,hn,H.common_iff i j⟩⟩
  rw [← H.exposed i j]
  exact (H.frames i).exposed_eq _ _ hn (H.common_iff i j)

theorem proper (h : i ≠ j) : ∃ c, ¬common v i j c := by
  obtain ⟨c,he⟩ := H.distinct i j h
  refine ⟨c, fun hc => ?_⟩
  have hz := (H.common_iff i j c).mpr hc
  rw [eval_diff,sub_eq_zero] at hz
  exact he.ne hz.symm

theorem sharing (h : next i s = .inr (j,t)) :
    part (v i) (fun c => OnSide c s) = body (v i) ∩ body (v j) := by
  obtain ⟨_,_,a,ha,he⟩ := H.internal i s j t h
  rw [← (H.frames i).side_eq s, ← H.exposed i j]
  ext x
  simp [he,eval_diff,ha.ne']

theorem paired (h : next i s = .inr (j,t)) :
    i ≠ j ∧ next j t = .inr (i,s) ∧
      part (v i) (fun c => OnSide c s) = part (v j) (fun c => OnSide c t) := by
  obtain ⟨hne,hrec,_⟩ := H.internal i s j t h
  exact ⟨hne,hrec,by rw [H.sharing h,H.sharing hrec, Set.inter_comm]⟩

theorem original [Fintype I] [Nonempty I] (h : next i s = .inl k) :
    coface g k = part (v i) (fun c => OnSide c s) := by
  obtain ⟨ho,hg⟩ := H.prescribed i s k h
  rw [← (H.frames i).side_eq s,hg]
  ext x
  constructor
  · rintro ⟨hx,hz⟩
    refine ⟨?_,hz⟩
    rw [H.cover,Set.mem_iUnion] at hx
    obtain ⟨j,hj⟩ := hx
    have hm := (H.frames j).exposed hj (g k) (fun c => H.inside j c k) hz
      (common v j i) (fun c hc => by simpa [ho] using H.touch j c k hc)
    apply convexHull_mono _ hm
    rintro _ ⟨c,⟨d,hd⟩,rfl⟩
    exact ⟨d,hd.symm⟩
  · rintro ⟨hx,hz⟩
    exact ⟨H.subset hx,hz⟩

end Certificate
end
end HexMesh
