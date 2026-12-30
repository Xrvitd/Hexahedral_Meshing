import Cone.Real
namespace HexMesh.Cone
noncomputable section
open scoped Classical

def mix (x y : Space) (t : ℝ) := (1-t) • x + t • y
lemma val_mix_pt (g : Form) (x y : Space) (t : ℝ) :
    val g (mix x y t) = (1-t)*val g x + t*val g y :=
  val_blend _ _ _ _ _ (by ring)
lemma mix_reverse (x y : Space) (t : ℝ) : mix y x (1-t) = mix x y t := by
  unfold mix
  rw [sub_sub_cancel,add_comm]

def Hits (S : Set Space) (x y : Space) : Prop :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, mix x y t ∈ S

lemma hits_symm {S : Set Space} {x y : Space} : Hits S x y ↔ Hits S y x := by
  suffices ∀ a b, Hits S a b → Hits S b a from ⟨this _ _,this _ _⟩
  rintro a b ⟨t,⟨h0,h1⟩,hc⟩
  exact ⟨1-t,⟨by linarith,by linarith⟩,by rwa [mix_reverse]⟩
lemma hits_end {S : Set Space} {x y : Space} (h : y ∈ S) : Hits S x y :=
  ⟨1,⟨zero_le_one, le_rfl⟩, by simpa [mix] using h⟩

def sector (v : Corner → Space) (s : Side) : Set Space :=
  part v (fun c => OnSide c s)
def Leaves (f : Walls) (v : Corner → Space) (x y : Space) (s : Side) : Prop :=
  val (inward f s) y < 0 ∧ Hits (sector v s) x y
def Transversal (f : Walls) (x y : Space) : Prop :=
  ∀ s t : Side, s ≠ t →
    val (inward f s) x * val (inward f t) y ≠ val (inward f t) x * val (inward f s) y

variable {f : Walls} {v : Corner → Space} {x y : Space}

lemma leaves_iff (H : Frame f v) (s : Side) :
    Leaves f v x y s ↔ val (inward f s) y < 0 ∧
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ mix x y t ∈ body v ∧ val (inward f s) (mix x y t) = 0 := by
  unfold Leaves Hits sector
  rw [← H.side_eq s]
  rfl
lemma last_intersection {g : Form} {x y : Space} {t a : ℝ}
    (hy : val g y < 0) (ht : 0 ≤ val g (mix x y t))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (he : val g (mix x y a) = 0) : t ≤ a := by
  rw [val_mix_pt] at he ht
  have hx : 0 ≤ val g x := by
    by_contra! h
    rcases ha.eq_or_lt with rfl|hp
    · simp at he; exact h.ne he
    · have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) h.le
      have h₂ := mul_neg_of_pos_of_neg hp hy
      linarith
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr (hy.trans_le hx))).mp
  linarith

lemma leave_unique (H : Frame f v) (g : Transversal f x y) {s t : Side}
    (hs : Leaves f v x y s) (ht : Leaves f v x y t) : s = t := by
  obtain ⟨ns,a,⟨ha,ha'⟩,ca,ea⟩ := (leaves_iff H s).1 hs
  obtain ⟨nt,b,⟨hb,hb'⟩,cb,eb⟩ := (leaves_iff H t).1 ht
  have eq : a = b := le_antisymm (last_intersection nt (H.half ca t) hb hb' eb)
    (last_intersection ns (H.half cb s) ha ha' ea)
  subst b
  by_contra h
  apply g _ _ h
  rw [val_mix_pt] at ea eb
  linear_combination (val (inward f t) y - val (inward f t) x) * ea -
    (val (inward f s) y - val (inward f s) x) * eb

lemma leave_exists (H : Frame f v) (hit : Hits (body v) x y) (hy : y ∉ body v) :
    ∃ s, Leaves f v x y s := by
  let g := inward f
  let S := Finset.univ.filter fun k => val (g k) y < 0
  let loss (k : Side) := val (g k) x - val (g k) y
  let r (k : Side) := val (g k) x / loss k
  obtain ⟨t,⟨ht,ht'⟩,hc⟩ := hit
  have nonempty : S.Nonempty := by
    rw [H.halfspaces] at hy
    push_neg at hy
    obtain ⟨k,hk⟩ := hy
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image S r nonempty
  have out (k) (hk : k ∈ S) : val (g k) y < 0 := (Finset.mem_filter.mp hk).2
  have inside (k) (hk : k ∈ S) : 0 ≤ val (g k) x := by
    have hy' := out k hk
    have hu := H.half hc k
    rw [val_mix_pt] at hu
    change 0 ≤ (1-t)*val (g k) x + t*val (g k) y at hu
    by_contra! h
    rcases ht.eq_or_lt with rfl|ht0
    · simp at hu; exact not_lt.mpr hu h
    · have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') h.le
      have h₂ := mul_neg_of_pos_of_neg ht0 hy'
      linarith
  have hp (k) (hk : k ∈ S) : 0 < loss k := sub_pos.mpr ((out k hk).trans_le (inside k hk))
  have he (k) : val (g k) (mix x y (r s)) = val (g k) x - r s * loss k := by
    rw [val_mix_pt]
    unfold loss
    ring
  have rs : r s ≤ 1 := by
    apply (div_le_iff₀ (hp s hs)).2
    unfold loss
    linarith [out s hs]
  have eq : val (g s) (mix x y (r s)) = 0 := by
    rw [he, sub_eq_zero]
    exact (div_mul_cancel₀ _ (hp s hs).ne').symm
  have r0 := div_nonneg (inside s hs) (hp s hs).le
  have le : t ≤ r s := last_intersection (out s hs) (H.half hc s) r0 rs eq
  refine ⟨s,(leaves_iff H s).2 ⟨out s hs,r s,⟨r0,rs⟩,H.halfspaces.mpr ?_,eq⟩⟩
  intro k
  change 0 ≤ val (g k) _
  by_cases hk : k ∈ S
  · rw [he, sub_nonneg]
    exact (le_div_iff₀ (hp k hk)).mp (hm k hk)
  have hk' : 0 ≤ val (g k) y := not_lt.mp fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have ht0 := H.half hc k
  change 0 ≤ val (g k) (mix _ _ _) at ht0
  rcases lt_or_ge (val (g k) x) 0 with hn|hn
  · rw [val_mix_pt] at ht0 ⊢
    nlinarith only [le,ht0,hn,hk']
  · rw [val_mix_pt]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr rs) hn) (mul_nonneg r0 hk')

def bit (P : Prop) : ℤ := if P then 1 else 0
lemma bit_yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
lemma bit_no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
def exits (f : Walls) (v : Corner → Space) (x y : Space) : ℤ :=
  ∑ s : Side, bit (Leaves f v x y s)

lemma leaves_count (H : Frame f v) (g : Transversal f x y) :
    bit (y ∈ body v) + exits f v x y = bit (Hits (body v) x y) := by
  by_cases hy : y ∈ body v
  · rw [bit_yes hy, bit_yes (hits_end hy)]
    have z : exits f v x y = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      exact bit_no fun h => not_lt.mpr (H.half hy s) h.1
    rw [z,add_zero]
  rw [bit_no hy,zero_add]
  by_cases hi : Hits (body v) x y
  · obtain ⟨s,hs⟩ := leave_exists H hi hy
    unfold exits
    rw [Finset.sum_eq_single s,bit_yes hs,bit_yes hi]
    · intro t _ ne
      exact bit_no fun ht => ne (leave_unique H g ht hs)
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [bit_no hi]
  apply Finset.sum_eq_zero
  intro s _
  refine bit_no ?_
  intro h
  obtain ⟨_,t,ht,hc,_⟩ := (leaves_iff H s).1 h
  exact hi ⟨t,ht,hc⟩
end
end HexMesh.Cone
