import Cone.ConeGate
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma upper_turn (h : Picture p o Ω) (i : Index) :
    J (p (wi i)) (p (wi (i+1))) (p (ai i)) o = sense p o 0 := by
  fin_cases i
  · exact (h.tile 1).flip.rot.spin.trans (by simp [winding])
  · exact (h.tile 4).spin.trans (one_mul _)
  · exact (h.tile 2).rot.rot.rot.spin.trans (one_mul _)
  · exact (h.tile 3).flip.spin.trans (by simp [winding])

lemma upper_lamp (h : Picture p o Ω) (op : TopOpen p o Ω) (i : Index)
    (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) n) :
    0 < n (hom (p (wi (i+2)))) ∧ 0 < n (hom (p (wi (i+3)))) ∧
    0 < n (hom (p (ui (i+2)))) ∧ 0 < n (hom (p (ui (i+3)))) := by
  have y := (upper_wall h (i+1)).1
  have z := (upper_wall h (i+3)).1
  have l := (lower_wall h (i+1)).1
  have r := (lower_wall h (i+3)).1
  rw [show i+1+1=i+2 from (by decide : ∀ j : Index, j+1+1=j+2) i] at y l
  rw [show i+3+1=i from (by decide : ∀ j : Index, j+3+1=j) i] at z r
  have v := bright_wall h op i s (i+2)
    ((by decide : ∀ j : Index, j+2 ≠ j) i) ((by decide : ∀ j : Index, j+2 ≠ j+1) i)
  have w := bright_wall h op i s (i+3)
    ((by decide : ∀ j : Index, j+3 ≠ j) i) ((by decide : ∀ j : Index, j+3 ≠ j+1) i)
  have b := y.rot.rot.lit (s.nonneg _ (h.points _)) s.b0 v
  have a := z.flip.rot.lit (s.nonneg _ (h.points _)) s.a0 w
  exact ⟨b,a,l.rot.rot.lit (s.nonneg _ (h.points _)) s.c0 b,
    r.flip.rot.lit (s.nonneg _ (h.points _)) s.d0 a⟩

/-- A separating plane through one waist edge. Perturb the upper wall
    by the plane through the same edge and the old interior point. -/
lemma separator (h : Picture p o Ω) (op : TopOpen p o Ω) (i : Index) :
    ∃ f : FormH, f (hom (p (wi i))) = 0 ∧ f (hom (p (ai i))) < 0 ∧
    ∀ j, 0 < f (hom (p (ui j))) := by
  obtain ⟨k,s⟩ := (upper_wall h i).2
  obtain ⟨_,_,a,b⟩ := upper_lamp h op i s
  let m : FormH := (sense p o 0 : ℝ) • plane (hom (p (wi i))) (hom (p (wi (i+1)))) (hom o)
  have z : m (hom (p (wi i)))=0 := by simp [m]
  have w : m (hom (p (wi (i+1))))=0 := by simp [m]
  have ev (x : Space) : m (hom x) = -((sense p o 0 : ℝ)*orient (p (wi i)) (p (wi (i+1))) x o) := by
    change (sense p o 0 : ℝ) * vol _ _ (hom o) (hom x) = _
    rw [swap₃,mul_neg]
    rfl
  have ma : m (hom (p (ai i))) < 0 := by
    rw [ev,neg_lt_zero,←upper_turn h i]
    exact pos_oriented (show J _ _ _ _ ≠ 0 by rw [upper_turn h i];exact h.good.2.1 0)
  have u := lower_wall h i
  have mu : 0 < m (hom (p (ui i))) := by
    rw [ev,←neg_mul,←Int.cast_neg,←u.2]
    exact pos_oriented (show J _ _ _ _ ≠ 0 by rw [u.2];exact neg_ne_zero.mpr (h.good.2.1 0))
  have mv := u.1.rot.rot.flip.lit w.ge z mu
  obtain ⟨e,r,t,v⟩ := (small_pos.and ((small_linear a (m (hom (p (ui (i+2)))))).and
    (small_linear b (m (hom (p (ui (i+3)))))))).exists
  refine ⟨k+e • m,?_,?_,?_⟩
  · simp [s.d0,z]
  · simpa only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,s.a0,zero_add]
      using mul_neg_of_pos_of_neg r ma
  · intro j
    rcases (show j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 from
      (by decide : ∀ j i : Index, j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3) j i) with d|d|d|d
    all_goals subst j
    · exact add_pos_of_nonneg_of_pos (s.nonneg _ (h.points _)) (mul_pos r mu)
    · exact add_pos_of_nonneg_of_pos (s.nonneg _ (h.points _)) (mul_pos r mv)
    · exact t
    · exact v
end
end HexMesh.Cone.Collar.Window
