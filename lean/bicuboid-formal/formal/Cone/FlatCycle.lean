import Cone.ParallelQuad
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800

def ai : Index → Shell.Id := ![3,2,1,0]
def wi : Index → Shell.Id := ![7,6,5,4]
def ui : Index → Shell.Id := ![11,10,9,8]

variable {p : Positions} {o : Space} {Ω : Set Space}

lemma upper_wall (h : Picture p o Ω) (i : Index) :
    D (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) ∧
      ∃ n, Support Ω o (p (ai i)) (p (ai (i+1))) (p (wi (i+1))) (p (wi i)) n := by
  fin_cases i
  · exact ⟨h.upper.xy,(h.tile 1).support⟩
  · exact ⟨h.upper.yz,(h.tile 4).flip.rot.support⟩
  · exact ⟨h.upper.zw,(h.tile 2).flip.rot.rot.support⟩
  · exact ⟨h.upper.wx,(h.tile 3).rot.support⟩

lemma lower_wall (h : Picture p o Ω) (i : Index) :
    D (p (wi i)) (p (wi (i+1))) (p (ui (i+1))) (p (ui i)) ∧
      J (p (wi i)) (p (wi (i+1))) (p (ui i)) o = -sense p o 0 := by
  fin_cases i
  · have k := (h.tile 8).rot
    exact ⟨k.diag,k.spin.trans (neg_one_mul _)⟩
  · have k := h.tile 5
    exact ⟨k.diag,k.spin.trans (neg_one_mul _)⟩
  · have k := (h.tile 7).flip.rot
    exact ⟨k.diag,k.spin.trans (congrArg Neg.neg (one_mul _))⟩
  · have k := (h.tile 9).flip.rot.rot
    exact ⟨k.diag,k.spin.trans (congrArg Neg.neg (one_mul _))⟩

lemma center_sign (h : Picture p o Ω) (i : Index) :
    J (p (ui i)) (p (ui (i+1))) (p (ui (i+3))) o = -sense p o 0 := by
  fin_cases i
  · exact (h.tile 6).rot.rot.spin.trans (neg_one_mul _)
  · exact (h.tile 6).rot.rot.rot.spin.trans (neg_one_mul _)
  · exact (h.tile 6).spin.trans (neg_one_mul _)
  · exact (h.tile 6).rot.spin.trans (neg_one_mul _)

lemma around_floor (h : Picture p o Ω) (q : Floor p o) {n : FormH}
    (v : ∀ j, 0 ≤ n (hom (p j))) (i : Index) (z : n (hom (p (ui i))) = 0) :
    n (hom (p (ui (i+1))))=0 ∧ n (hom (p (ui (i+3))))=0 ∧ n (hom (p (wi i)))=0 := by
  obtain ⟨m,mo,b⟩ := q
  obtain ⟨u,j⟩ := lower_wall h i
  obtain ⟨d,k⟩ := lower_wall h (i+3)
  rw [show i+3+1=i from (by decide : ∀ k : Index, k+3+1=k) i] at d k
  have s := center_sign h i
  have nz : J (p (ui i)) (p (ui (i+1))) (p (ui (i+3))) o ≠ 0 := by
    rw [s]; exact neg_ne_zero.mpr (h.good.2.1 0)
  have a : J (p (ui i)) (p (ui (i+3))) (p (wi i)) o = -sense p o 0 :=
    (d.rot.shift _).trans ((d.shift _).trans k)
  have c : J (p (ui i)) (p (wi i)) (p (ui (i+1))) o = -sense p o 0 :=
    (u.rot.rot.shift _).trans ((u.rot.shift _).trans ((u.shift _).trans j))
  have wu (j : Index) : 4 ≤ ui j := by fin_cases j <;> decide
  have ww (j : Index) : 4 ≤ wi j := by fin_cases j <;> decide
  exact Floor.center nz (a.trans s.symm) (c.trans s.symm) (b _ (wu _)) (b _ (wu _))
    (b _ (wu _)) (b _ (ww _)) mo z (v _) (v _) (v _)

lemma interior_light (h : Picture p o Ω) (q : Floor p o) {n : FormH}
    (v : ∀ j, 0 ≤ n (hom (p j))) (j : Index) (pj : 0 < n (hom (p (wi j)))) (i : Index) :
    0 < n (hom (p (ui i))) := by
  apply lt_of_le_of_ne (v _)
  intro z
  have a := around_floor h q v i z.symm
  have b := around_floor h q v _ a.1
  have c := around_floor h q v _ b.1
  have d := around_floor h q v _ a.2.1
  rcases (show j=i ∨ j=i+1 ∨ j=i+1+1 ∨ j=i+3 from
    (by decide : ∀ j i : Index, j=i ∨ j=i+1 ∨ j=i+1+1 ∨ j=i+3) j i) with r|r|r|r
  all_goals subst j
  · exact pj.ne' a.2.2
  · exact pj.ne' b.2.2
  · exact pj.ne' c.2.2
  · exact pj.ne' d.2.2
end
end HexMesh.Cone.Collar.Redraw
