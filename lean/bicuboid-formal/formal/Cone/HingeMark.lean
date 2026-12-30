import Cone.LensLow
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


/-- The two side faces through a particular waist edge lie in one plane. -/
def Flat (p : Positions) (i : Index) : Prop :=
  orient (p (wi i)) (p (wi (i+1))) (p (ai i)) (p (ui i)) = 0

lemma flat_iff (h : Picture p o Ω) (i : Index)
    (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) n) :
    Flat p i ↔ n (hom (p (ui i))) = 0 := by
  have z := nzJ (show J (p (wi i)) (p (wi (i+1))) (p (ai i)) o ≠ 0 by
    rw [upper_turn h i];exact h.good.2.1 0)
  have e := height z n s.d0 s.c0 s.a0 s.pos.ne' (hom (p (ui i)))
  rw [Flat,orient]
  unfold orient at z
  constructor
  · intro k
    rw [k,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right z
  · intro k
    rw [k,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left s.pos.ne'

lemma flat_swap (p : Positions) (i : Index) :
    Flat (swapEnds p) (i+2) ↔ Flat p i := by
  have a : swapEnds p (wi (i+2)) = p (wi i) := by fin_cases i <;> rfl
  have b : swapEnds p (wi (i+2+1)) = p (wi (i+1)) := by fin_cases i <;> rfl
  have c : swapEnds p (ai (i+2)) = p (ui i) := by fin_cases i <;> rfl
  have d : swapEnds p (ui (i+2)) = p (ai i) := by fin_cases i <;> rfl
  rw [Flat,Flat,a,b,c,d,orient,orient,swap₃,neg_eq_zero]

lemma Lens.flat (h : Lens p q o n l L) (a : Vista p o Ω) (i : Index) :
    Flat q i ↔ Flat p i := by
  obtain ⟨m,s⟩ := (upper_wall a.pic i).2
  have g := h.land _ (ui_ge i)
  rw [flat_iff a.pic i s,flat_iff (h.view a).pic i (h.up a.pic i s),
    transfer (h.orig.pos h.center) m g,mul_eq_zero]
  exact (or_iff_right g.1.ne').symm

lemma flat_low (u : LowerPlan p o) (r : Room u.f u.s o u.l L)
    (a : Vista p o Ω) (i : Index) : Flat (turnBottom u L) i ↔ Flat p i := by
  rw [←flat_swap,←flat_swap p i]
  exact (low_lens u r a).flat a.swap _

lemma shine (a : Vista p o Ω) (i : Index) (z : ¬ Flat p i)
    (s : Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) n) :
    0 < n (hom (p (ui i))) ∧ 0 < n (hom (p (ui (i+1)))) := by
  have y : 0 < n (hom (p (ui i))) :=
    lt_of_le_of_ne (s.nonneg _ (a.pic.points _)) (fun e => z ((flat_iff a.pic i s).mpr e.symm))
  exact ⟨y,(lower_wall a.pic i).1.rot.rot.flip.lit s.c0.ge s.d0 y⟩
end
end HexMesh.Cone.Collar.Window
