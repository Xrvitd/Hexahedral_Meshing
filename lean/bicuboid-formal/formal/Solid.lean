import Partition
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Full dimension and disjointness use the ordinary Euclidean topology.
The final two lemmas recover the convex hull of the boundary from inequalities.
-/
namespace HexMesh
open Filter Topology
noncomputable section

variable {f : Walls} {v : Corner → Space}

/-- A supporting functional which is nonconstant on the set is positive
throughout the interior, even when an exterior face has dimension below two. -/
lemma positive_inside {S : Set Space} {x y : Space} (g : Form) (hx : x ∈ interior S)
    (hn : ∀ z ∈ S, 0 ≤ val g z) (hy : 0 < val g y) : 0 < val g x := by
  let r (a : ℝ) := (1+a) • x + (-a) • y
  have cont : Continuous r :=
    (continuous_const.add continuous_id').smul continuous_const |>.add
      (continuous_id'.neg.smul continuous_const)
  have ht : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have h := cont.tendsto 0
    rw [show r 0 = x by simp [r]] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), r a ∈ S :=
    ht.eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨a,ha,hx'⟩ := (eventually_mem_nhdsWithin.and he).exists
  have h0 : 0 < a := ha
  have h1 := hn _ hx'
  rw [show r a = _ from rfl, show val g (r a) =
    (1+a)*val g x + (-a)*val g y from val_blend g x y _ _ (by ring)] at h1
  nlinarith only [h0,hy,h1]

lemma val_cont (g : Form) : Continuous (val g) := by
  unfold val
  exact (((continuous_const.mul (continuous_apply 0)).add
    (continuous_const.mul (continuous_apply 1))).add
    (continuous_const.mul (continuous_apply 2))).add continuous_const

lemma strict_interior {I : Type} [Finite I] (g : I → Form) {S : Set Space}
    (he : ∀ x, x ∈ S ↔ ∀ k, 0 ≤ val (g k) x) {x : Space}
    (hx : ∀ k, 0 < val (g k) x) : x ∈ interior S := by
  let T := ⋂ i, {y | 0 < val (g i) y}
  have ho : IsOpen T := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (val_cont _)
  have hs : T ⊆ S := by
    intro z hz
    exact (he z).mpr fun i => le_of_lt (Set.mem_iInter.mp hz i)
  apply interior_maximal hs ho
  exact Set.mem_iInter.mpr hx

lemma Frame.full (H : Frame f v) : (interior (body v)).Nonempty := by
  let a : Corner := (false,false,false)
  let b : Corner := (true,true,true)
  refine ⟨(1/2 : ℝ) • v a + (1/2 : ℝ) • v b,strict_interior (inward f)
    (fun _ => H.halfspaces) ?_⟩
  intro s
  rw [val_blend _ _ _ _ _ (by norm_num)]
  have p := H.walls a s
  have q := H.walls b s
  have hne : ¬(OnSide a s ∧ OnSide b s) := by
    rintro ⟨ha,hb⟩
    have r : testBit a s.1 = testBit b s.1 := ha.trans hb.symm
    have e (i : Axis) : testBit a i ≠ testBit b i := by fin_cases i <;> decide
    exact e _ r
  split at p <;> split at q
  · exact False.elim (hne ⟨‹_›,‹_›⟩)
  all_goals linarith only [p,q]

lemma Frame.interior_iff (H : Frame f v) (x : Space) :
    x ∈ interior (body v) ↔ ∀ s, 0 < val (inward f s) x := by
  refine ⟨fun hx s => ?_, strict_interior _ (fun _ => H.halfspaces)⟩
  let c : Corner := (!s.2,!s.2,!s.2)
  have e : ¬OnSide c s := by
    have hc (i : Axis) : testBit c i = !s.2 := by fin_cases i <;> rfl
    simp [OnSide,hc]
  have hh := H.walls c s
  rw [if_neg e] at hh
  exact positive_inside _ hx (fun _ h => H.half h s) hh

theorem Certificate.separate {I B : Type} {g : B → Form} {u : I → Form}
    {w : I → Walls} {q : I → Corner → Space} {n : Link I B} {o : B → I × Side}
    (H : Certificate g u w q n o) {i j : I} (hne : i ≠ j) :
    Disjoint (interior (body (q i))) (body (q j)) := by
  rw [Set.disjoint_left]
  intro x hx hj
  obtain ⟨c,hc⟩ := H.distinct i j hne
  have h := positive_inside (diff u i j) hx
    (fun z hz => by rw [eval_diff]; exact sub_nonneg.mpr (H.minimize hz j))
    (y := q i c) (by rw [eval_diff]; exact sub_pos.mpr hc)
  rw [eval_diff] at h
  exact (not_lt_of_ge (H.minimize hj i)) (sub_pos.mp h)

variable {B : Type} {g : B → Form}

lemma reach [Fintype B] (x d : Space) (hx : ∀ k, 0 < val (g k) x)
    (hd : ∃ k, val (g k) d < (g k).w) :
    ∃ t : ℝ, 0 < t ∧ ∃ k, x + t • d ∈ coface g k := by
  classical
  let loss := fun k => (g k).w - val (g k) d
  let S := Finset.univ.filter fun k => 0 < loss k
  let r := fun k => val (g k) x / loss k
  have hS : S.Nonempty := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_pos.mpr hk⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S r hS
  have hp : 0 < loss i := (Finset.mem_filter.mp hi).2
  have hr : 0 < r i := div_pos (hx _) hp
  have eq (k : B) : val (g k) (x + r i • d) = val (g k) x - r i * loss k := by
    simp only [val, loss,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨r i,hr,i,?_,?_⟩
  · intro k
    rw [eq,sub_nonneg]
    by_cases h : 0 < loss k
    · exact (le_div_iff₀ h).mp (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp h)).trans (hx k).le
  · rw [eq,show r i = _ from rfl]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm

lemma hull_boundary [Fintype B] (d : Space) (hf : ∃ k, val (g k) d < (g k).w)
    (hb : ∃ k, val (g k) (-d) < (g k).w)
    (S : Set Space) (hS : Convex ℝ S) (h : ∀ k, coface g k ⊆ S) : domain g ⊆ S := by
  intro x hx
  by_cases h0 : ∃ k, val (g k) x = 0
  · obtain ⟨k,hk⟩ := h0
    exact h k ⟨hx,hk⟩
  have hs (k : B) : 0 < val (g k) x :=
    lt_of_le_of_ne (hx k) (fun e => h0 ⟨k,e.symm⟩)
  obtain ⟨a,ha,i,hi⟩ := reach x d hs hf
  obtain ⟨b,hb,j,hj⟩ := reach x (-d) hs hb
  have hab : 0 < a+b := add_pos ha hb
  have eq : b/(a+b) + a/(a+b) = 1 := by rw [← add_div,add_comm b,div_self hab.ne']
  have he := hS (h i hi) (h j hj) (div_pos hb hab).le (div_pos ha hab).le eq
  convert he using 1
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  field_simp
  ring

end
end HexMesh
