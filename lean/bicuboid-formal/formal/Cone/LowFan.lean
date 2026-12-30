import Cone.TwinSweep
namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive Set Filter Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {p : Positions} {o : Space} {Ω : Set Space}

def Floor (p : Positions) (o : Space) :=
  ∃ l : FormH, 0 < l (hom o) ∧ ∀ i : Id, 4 ≤ i → l (hom (p i)) = 0

lemma Picture.floor (h : Picture p o Ω) (n : ¬BottomOpen p o Ω) : Floor p o := by
  obtain ⟨l,s⟩ := h.lower.cap
  have z : l (hom (p 5)) = 0 :=
    (s.nonneg _ (h.points 5)).eq_or_lt.elim Eq.symm (fun x => False.elim (n ⟨l,s,x⟩))
  obtain ⟨u,v,w⟩ := h.lower.spread s.a0 s.b0 s.c0 s.d0 z
  refine ⟨l,s.pos,?_⟩
  intro i hi
  fin_cases i <;> first | (exfalso; exact (by decide : ¬_) hi) | skip
  all_goals first | exact u | exact z | exact w | exact v | exact s.a0 | exact s.b0 | exact s.c0 | exact s.d0

lemma Floor.mirror (h : Floor p o) : Floor (Collar.mirror p) o := by
  obtain ⟨l,s,v⟩ := h
  refine ⟨l,s,?_⟩
  intro i hi
  fin_cases i <;> first | (exfalso; exact (by decide : ¬_) hi) | skip
  all_goals first | exact v 4 (by decide) | exact v 5 (by decide) | exact v 6 (by decide) |
    exact v 7 (by decide) | exact v 8 (by decide) | exact v 9 (by decide) |
    exact v 10 (by decide) | exact v 11 (by decide)

namespace Floor
open Sweep.Equator
lemma center {Q B C Y O : H} {m n : FormH}
    (nz : sgn (vol Q B C O) ≠ 0)
    (b : sgn (vol Q C Y O) = sgn (vol Q B C O))
    (c : sgn (vol Q Y B O) = sgn (vol Q B C O))
    (q0 : m Q=0) (b0 : m B=0) (c0 : m C=0) (y0 : m Y=0) (mo : 0 < m O)
    (h : n Q=0) (nb : 0 ≤ n B) (nc : 0 ≤ n C) (ny : 0 ≤ n Y) :
    n B=0 ∧ n C=0 ∧ n Y=0 := by
  have nv : vol Q B C O ≠ 0 := by intro u;apply nz;rw [u,sgn_zero]
  obtain ⟨x,j,k,t,eq⟩ := expand4 nv Y
  have wt := congrArg m eq
  simp only [map_add,map_smul,smul_eq_mul,q0,b0,c0,y0,mul_zero,zero_add] at wt
  have ht0 : t = 0 := (mul_eq_zero.mp wt.symm).resolve_right mo.ne'
  have jj : j < 0 := by
    have s : sgn (-vol Q C Y O) = -sgn (vol Q B C O) := by rw [sgn_minus,b]
    refine coef_neg nz s ?_
    rw [eq]
    simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have kk : k < 0 := by
    have s : sgn (-vol Q Y B O) = -sgn (vol Q B C O) := by rw [sgn_minus,c]
    refine coef_neg nz s ?_
    rw [eq]
    simp only [vol,asRow,four,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have v := congrArg n eq
  simp only [map_add,map_smul,smul_eq_mul,h,ht0,mul_zero,zero_add,zero_mul,add_zero] at v
  have a := mul_nonpos_of_nonpos_of_nonneg jj.le nb
  have d := mul_nonpos_of_nonpos_of_nonneg kk.le nc
  have c1 : j*n B=0 := by linarith
  have c2 : k*n C=0 := by linarith
  exact ⟨(mul_eq_zero.mp c1).resolve_left jj.ne,(mul_eq_zero.mp c2).resolve_left kk.ne,by linarith⟩

lemma fan (low : Floor p o) (ad : Admissible p o)
    {n : FormH} (nn : ∀ i, 0 ≤ n (hom (p i))) (z : n (hom (p 10))=0) :
    n (hom (p 9))=0 ∧ n (hom (p 11))=0 ∧ n (hom (p 6))=0 := by
  obtain ⟨m,mo,mm⟩ := low
  have h (i : Face) (u : winding i = -1) :
      J (p (face i).d) (p (face i).a) (p (face i).c) o = -sense p o 0 := by
    rw [(ad.1 i).rot.rot.shift,(ad.1 i).rot.shift,(ad.1 i).shift]
    change sense p o i = _
    rw [ad.2.2 i,u,neg_one_mul]
  have a : J (p 10) (p 9) (p 11) o = -sense p o 0 := h 6 (by decide)
  have b : J (p 10) (p 11) (p 6) o = -sense p o 0 := h 8 (by decide)
  have c : J (p 10) (p 6) (p 9) o = -sense p o 0 := h 5 (by decide)
  have w : J (p 10) (p 9) (p 11) o ≠ 0 := by rw [a];exact neg_ne_zero.mpr (ad.2.1 0)
  exact center w (b.trans a.symm) (c.trans a.symm) (mm 10 (by decide))
    (mm 9 (by decide)) (mm 11 (by decide)) (mm 6 (by decide)) mo z (nn _) (nn _) (nn _)

end Floor
end
end HexMesh.Cone.Collar
