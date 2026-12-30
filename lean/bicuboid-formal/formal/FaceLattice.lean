import Geometry

/-!
For a certified frame, the vertex sets cut out by supporting affine functions
are exactly the subcubes. Empty and full faces are included.
-/
namespace HexMesh
noncomputable section

variable {f : Walls} {v : Corner → Space}

/-- A possibly empty face of the Boolean cube. Each bit may be used if it occurs
in that position somewhere in the subset. -/
def Subcube (P : Corner → Prop) : Prop :=
  ∀ c, (∀ i, ∃ d, P d ∧ testBit d i = testBit c i) → P c

def Zeros (v : Corner → Space) (P : Corner → Prop) : Prop :=
  ∃ g : Form, (∀ c, 0 ≤ val g (v c)) ∧ (∀ c, val g (v c) = 0 ↔ P c)

lemma Frame.vertex (_H : Frame f v) (c : Corner) : v c ∈ body v :=
  subset_convexHull ℝ _ (Set.mem_range_self c)

lemma testBit_ext {c d : Corner} (h : ∀ i, testBit c i = testBit d i) : c = d :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

lemma Frame.injective (H : Frame f v) : Function.Injective v := by
  intro c d eq
  apply testBit_ext
  intro i
  exact (H.side c (i,testBit d i)).2.mp (eq.symm ▸
    (H.side d (i,testBit d i)).2.mpr rfl)

lemma Frame.opposite (H : Frame f v) (c : Corner) (i : Axis) :
    0 < val (inward f (i,!testBit c i)) (v c) := by
  obtain ⟨hl,he⟩ := H.side c (i,!testBit c i)
  refine lt_of_le_of_ne hl fun h => ?_
  have t : testBit c i = !testBit c i := he.mp h.symm
  cases e : testBit c i <;> simp [e] at t

lemma Frame.recombine (H : Frame f v) (g : Form) (hn : ∀ c, 0 ≤ val g (v c))
    (a b c : Corner) (ha : val g (v a) = 0) (hb : val g (v b) = 0)
    (hc : ∀ i, testBit c i = testBit a i ∨ testBit c i = testBit b i) :
    val g (v c) = 0 := by
  let x := (1/2 : ℝ) • v a + (1/2 : ℝ) • v b
  have eq (p : Form) : val p x = 1/2 * val p (v a) + 1/2 * val p (v b) :=
    val_blend p _ _ _ _ (by norm_num)
  have hx (s : Side) : 0 ≤ val (inward f s) x := by
    rw [eq]
    linarith only [(H.side a s).1, (H.side b s).1]
  have hs (i : Axis) : 0 < val (inward f (i,!testBit c i)) x := by
    rw [eq]
    rcases hc i with e|e
    · rw [e]
      linarith only [H.opposite a i, (H.side b (i,!testBit a i)).1]
    · rw [e]
      linarith only [H.opposite b i, (H.side a (i,!testBit b i)).1]
  obtain ⟨w,hwc,hw,_,he⟩ := H.weights hx
  have h0 : ∑ i, w i * val g (v i) = 0 := by rw [he,eq,ha,hb]; ring
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hw i) (hn i))).mp h0
  exact (mul_eq_zero.mp (h c (Finset.mem_univ _))).resolve_left (hwc c hs).ne'

lemma Frame.subcube (H : Frame f v) {P : Corner → Prop} (hp : Zeros v P) : Subcube P := by
  obtain ⟨g,hn,he⟩ := hp
  intro c h
  obtain ⟨a,ha,ea⟩ := h 0
  obtain ⟨b,hb,eb⟩ := h 1
  obtain ⟨d,hd,ed⟩ := h 2
  let q := (a.1,b.2.1,b.2.2)
  have hq : val g (v q) = 0 := by
    refine H.recombine g hn a b q ((he a).mpr ha) ((he b).mpr hb) ?_
    intro i
    fin_cases i
    · left; rfl
    · right; rfl
    · right; rfl
  refine (he c).mp (H.recombine g hn q d c hq ((he d).mpr hd) ?_)
  intro i
  fin_cases i
  · exact Or.inl ea.symm
  · exact Or.inl eb.symm
  · exact Or.inr ed.symm

def addForm (p q : Form) := linearMix 1 1 p q

@[simp] lemma eval_add (p q : Form) (x : Space) :
    val (addForm p q) x = val p x + val q x := by simp [addForm,val_mix]

lemma Zeros.and {P R : Corner → Prop} (hp : Zeros v P) (hr : Zeros v R) :
    Zeros v (fun c => P c ∧ R c) := by
  obtain ⟨p,hpn,hpz⟩ := hp
  obtain ⟨r,hrn,hrz⟩ := hr
  refine ⟨addForm p r, fun c => ?_, fun c => ?_⟩
  · rw [eval_add]
    exact add_nonneg (hpn c) (hrn c)
  · simp only [eval_add, ← hpz, ← hrz]
    constructor
    · intro h
      constructor <;> linarith only [h,hpn c,hrn c]
    · rintro ⟨h,k⟩; rw [h,k,add_zero]

lemma Frame.anyBit (H : Frame f v) (P : Corner → Prop) (i : Axis) :
    Zeros v (fun c => ∃ d, P d ∧ testBit d i = testBit c i) := by
  classical
  have atBit (b : Bool) : Zeros v (fun c => testBit c i = b) :=
    ⟨inward f (i,b),fun c => (H.side c (i,b)).1, fun c => (H.side c (i,b)).2⟩
  let A (b : Bool) := ∃ d, P d ∧ testBit d i = b
  change Zeros v (fun c => A (testBit c i))
  by_cases l : A false <;> by_cases r : A true
  · have h : ∀ b, A b := by rintro (_|_) <;> assumption
    exact ⟨⟨0,0,0,0⟩, fun _ => by simp [val], fun c => iff_of_true (by simp [val]) (h _)⟩
  · have h (b : Bool) : A b ↔ b = false := by cases b <;> simp [l,r]
    simpa only [h] using atBit false
  · have h (b : Bool) : A b ↔ b = true := by cases b <;> simp [l,r]
    simpa only [h] using atBit true
  · have h : ∀ b, ¬ A b := by rintro (_|_) <;> assumption
    exact ⟨⟨0,0,0,1⟩, fun _ => by simp [val], fun c => iff_of_false (by simp [val]) (h _)⟩

lemma Frame.face_iff (H : Frame f v) (P : Corner → Prop) : Zeros v P ↔ Subcube P := by
  refine ⟨H.subcube, fun h => ?_⟩
  let A := fun (i : Axis) c => ∃ d, P d ∧ testBit d i = testBit c i
  have eq : P = fun c => A 0 c ∧ A 1 c ∧ A 2 c := by
    funext c
    apply propext
    constructor
    · intro hp
      exact ⟨⟨c,hp,rfl⟩,⟨c,hp,rfl⟩,⟨c,hp,rfl⟩⟩
    · rintro ⟨a,b,d⟩
      apply h c
      intro i
      fin_cases i
      · exact a
      · exact b
      · exact d
  exact eq.symm ▸ (H.anyBit P 0).and ((H.anyBit P 1).and (H.anyBit P 2))

lemma Frame.exposed_eq (H : Frame f v) (P : Corner → Prop) (g : Form)
    (hn : ∀ c, 0 ≤ val g (v c)) (he : ∀ c, val g (v c) = 0 ↔ P c) :
    {x ∈ body v | val g x = 0} = part v P := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hz⟩
    exact H.exposed hx g hn hz P (fun c => (he c).mp)
  · intro x hx
    have b : x ∈ body v := convexHull_mono (by
      rintro _ ⟨c,_,rfl⟩; exact ⟨c,rfl⟩) hx
    have hl : 0 ≤ val g x := nonneg_hull (by rintro _ ⟨c,rfl⟩; exact hn c) b
    have hr : 0 ≤ val (negRow g) x := by
      refine nonneg_hull ?_ hx
      rintro _ ⟨c,hp,rfl⟩
      rw [eval_neg,(he c).mpr hp,neg_zero]
    rw [eval_neg] at hr
    exact ⟨b,le_antisymm (neg_nonneg.mp hr) hl⟩

lemma Frame.side_eq (H : Frame f v) (s : Side) :
    {x ∈ body v | val (inward f s) x = 0} = part v (fun c => OnSide c s) :=
  H.exposed_eq _ _ (fun c => (H.side c s).1) (fun c => (H.side c s).2)

end
end HexMesh
