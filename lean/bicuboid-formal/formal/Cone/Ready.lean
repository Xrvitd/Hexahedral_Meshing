import Cone.Rise
/-! Orientations and diagonal relations suffice for the inner shell. No
assumption about global convexity of the intermediate shell is used. -/
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive Proj
noncomputable section

def Admissible (p : Positions) (o : Space) :=
  (∀ i, D (p (face i).a) (p (face i).b) (p (face i).c) (p (face i).d)) ∧
  (∀ i, sense p o i ≠ 0) ∧ ∀ i, sense p o i = winding i * sense p o 0
variable {p : Positions} {o : Space}

lemma original {Ω : Set Space} (e : Embedded p Ω) (v : View Ω o) (r : ∀ i, Regular p o i) :
    Admissible p o := by
  refine ⟨fun i => ?_,fun i => sense_ne (r i),coherent e v r⟩
  obtain ⟨q,h⟩ := ordering r
  rw [←h.a,←h.b,←h.c,←h.d]
  exact ⟨1,(q i).b,(q i).c,(q i).d,zero_lt_one,(q i).hb,(q i).hc,(q i).hd,
    by rw [one_smul,(q i).diagonal]⟩

lemma independent (a b d o : Space) (nz : J a b d o ≠ 0) (u v w t : ℝ)
    (eq : u • hom a + v • hom b + w • hom d + t • hom o = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ t = 0 := by
  let x : H := ![v,w,t,u+v+w+t]
  let r := simplexAxes a b d o
  have h : r.det ≠ 0 := nzJ nz
  have z : Axes.chart h x = Axes.chart h 0 := by
    rw [map_zero,Axes.apply_chart,Axes.formula]
    change (u+v+w+t-v-w-t) • hom a + v • hom b + w • hom d + t • hom o = _
    rwa [show u+v+w+t-v-w-t=u by ring]
  have y := (Axes.chart h).injective z
  have l : v = 0 := congrFun y 0
  have m : w = 0 := congrFun y 1
  have n : t = 0 := congrFun y 2
  have g : u+v+w+t=0 := congrFun y 3
  exact ⟨by linarith,l,m,n⟩

lemma Admissible.order (l : Admissible p o) : ∃ q, Ordered p o q := by
  have atFace (i : Face) : ∃ q : Shape, q.A=p (face i).a ∧ q.B=p (face i).b ∧ q.C=p (face i).c ∧
      q.D=p (face i).d ∧ q.O=o := by
    obtain ⟨α,β,γ,δ,A,B,C,D',eq⟩ := l.1 i
    have eq' := congrArg (fun z : H => α⁻¹ • z) eq
    dsimp only at eq'
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      inv_mul_cancel₀ A.ne',one_smul] at eq'
    exact ⟨⟨⟨_,_,_,_,independent _ _ _ _ (l.2.1 i)⟩,_,_,_,_,mul_pos (inv_pos.mpr A) B,
       mul_pos (inv_pos.mpr A) C,mul_pos (inv_pos.mpr A) D',eq'⟩,rfl,rfl,rfl,rfl,rfl⟩
  choose q qa qb qc qd qo using atFace
  exact ⟨q,qa,qb,qc,qd,qo⟩

end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Adaptive
open Ratios HexMesh.Cone.Collar
noncomputable section
variable {p : Positions} {o : Space} {q : Face → Shape}
private lemma inner_pair (l : Admissible p o) (h : Ordered p o q)
    (r w : Id → Scale) (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i) (m : Mode) (ok : m = .direct → Same p i j)
    (red : (eqn q true i j m).Holds r) (blue : (eqn q false i j m).Holds w) :
    Realizes m.size (fun z => outer p o r w i z + outer p o r w j z) := by
  have nz (k : Face) : orient (q k).A (q k).B (q k).D (q k).O ≠ 0 := by
    rw [h.a,h.b,h.d,h.apex]; exact nzJ (l.2.1 k)
  have ai : (q i).A = (q j).A := by rw [h.a,h.a,a]
  have bi : (q i).B = (q j).B := by rw [h.b,h.b,b]
  have oi : (q i).O = (q j).O := by rw [h.apex,h.apex]
  have spin : sgn (orient (q j).A (q j).B (q j).D (q j).O) =
      -sgn (orient (q i).A (q i).B (q i).D (q i).O) := by
    simp only [h.a,h.b,h.d,h.apex]
    change sense p o j = -sense p o i
    rw [l.2.2 j,l.2.2 i,t,neg_mul]
  have boundary (k : Face) (z : Test) :
      sgn (orient (leaf q r w k).A (leaf q r w k).B (leaf q r w k).D (leaf q r w k).O) *
      (leaf q r w k).boundary z = outer p o r w k z := by
    simp only [Sheet.boundary,leaf,h.a,h.b,h.c,h.d,h.apex,outer,sense,footprint,patch]
  cases m with
  | direct =>
    apply ((leaf q r w i).straight (leaf q r w j) (nz i) (nz j) ai bi oi
      (congrArg r a) (congrArg w b) ((exact_test h i j).mp (ok rfl)) red blue spin).pointwise
    intro z
    rw [boundary,boundary]
  | forward =>
    apply ((leaf q r w i).joint (leaf q r w j) (nz i) (nz j) ai bi oi
      (congrArg r a) (congrArg w b) red blue spin).pointwise
    intro z
    rw [boundary,boundary]
  | reverse =>
    apply ((leaf q r w j).joint (leaf q r w i) (nz j) (nz i) ai.symm bi.symm oi.symm
      (congrArg r a.symm) (congrArg w b.symm) red blue ((_root_.neg_neg _).symm.trans (congrArg Neg.neg spin.symm))).pointwise
    intro z
    rw [boundary,boundary,add_comm]

private lemma active (l : Admissible p o) (h : Ordered p o q)
    (r w : Id → Scale) (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i) (d f : Bool) (ok : d = true → Same p i j)
    (red : (eqn q true i j (select d f)).Holds r) (blue : (eqn q false i j (select d f)).Holds w) :
    Realizes (fee d) (fun z => outer p o r w i z + outer p o r w j z) := by
  rw [←price d f]
  refine inner_pair l h r w i j a b t _ ?_ red blue
  intro g
  apply ok
  cases d <;> cases f <;> simp_all only [select, Bool.false_eq_true, if_false, if_true,
    reduceCtorEq]

theorem project (l : Admissible p o)
    (m : Mask) (allowed : m.Allowed p) : Realizes m.size (outside p o) := by
  obtain ⟨q,h⟩ := l.order
  obtain ⟨r,r0,r1,r2,r3,r4⟩ := weights q m true
  obtain ⟨w,w0,w1,w2,w3,w4⟩ := weights q m false
  obtain ⟨a,b,c,d,f⟩ := allowed
  have a0 := active l h r w 0 1 rfl rfl (by decide) _ _ a r0 w0
  have a1 := active l h r w 2 3 rfl rfl (by decide) _ _ b r1 w1
  have a2 := active l h r w 4 5 rfl rfl (by decide) _ _ c r2 w2
  have a3 := active l h r w 6 7 rfl rfl (by decide) _ _ d r3 w3
  have a4 := active l h r w 8 9 rfl rfl (by decide) _ _ f r4 w4
  apply ((((a0.add a1).add a2).add a3).add a4).pointwise
  intro z
  refine (ring_sum (fun i => outer p o r w i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (patch p o r w z) _

end
end HexMesh.Cone.Shell.Adaptive
