import Cone.Tight
import Cone.Ahead

namespace HexMesh.Cone.Shell.Adaptive
open Ratios HexMesh.Cone.Collar
noncomputable section
variable {p : Positions} {o : Space} {q : Face → Shape}
def Better (q : Face → Shape) (i j : Face) (m : Mode) (take : Bool) :=
  take = true → match m with
      | .direct => False | .forward => (q j).b < (q i).b | .reverse => (q i).b < (q j).b

lemma flex_pair (l : Admissible p o) (h : Ordered p o q)
    (r w : Id → Scale) (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i) (m : Mode) (ok : m = .direct → Same p i j)
    (take : Bool) (high : Better q i j m take)
    (red : (eqn q true i j m).Holds r) (blue : (eqn q false i j m).Holds w) :
    Realizes (if take then 159 else m.size) (fun z => outer p o r w i z + outer p o r w j z) := by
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
  cases take
  · simp only [Bool.false_eq_true,if_false]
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

  · simp only [if_true]
    cases m with
    | direct => exact (high rfl).elim
    | forward =>
      apply ((leaf q r w i).tight (leaf q r w j) (high rfl) (nz i) (nz j) ai bi oi
        (congrArg r a) (congrArg w b) red blue spin).pointwise
      intro z
      rw [boundary,boundary]
    | reverse =>
      apply ((leaf q r w j).tight (leaf q r w i) (high rfl) (nz j) (nz i) ai.symm bi.symm oi.symm
        (congrArg r a.symm) (congrArg w b.symm) red blue ((_root_.neg_neg _).symm.trans (congrArg Neg.neg spin.symm))).pointwise
      intro z
      rw [boundary,boundary,add_comm]

def Eligible (q : Face → Shape) (m o : Mask) :=
  Better q 0 1 m.u o.a ∧ Better q 2 3 m.v o.b ∧ Better q 4 5 m.w o.c ∧
    Better q 6 7 m.x o.d ∧ Better q 8 9 m.y o.e

def charge (m : Mode) (k : Bool) : ℕ := if k then 159 else m.size
def bill (m v : Mask) := charge m.u v.a + charge m.v v.b + charge m.w v.c +
  charge m.x v.d + charge m.y v.e
lemma can_direct {a b : Bool} {i j : Face} (h : a = true → Same p i j) :
    select a b = .direct → Same p i j := by
  intro e
  apply h
  cases a <;> cases b <;> simp_all [select]

theorem dispatch (l : Admissible p o)
    (h : Ordered p o q) (m : Mask) (allowed : m.Allowed p) (opt : Mask)
    (ok : Eligible q m opt) : Realizes (bill m opt) (outside p o) := by
  obtain ⟨r,r0,r1,r2,r3,r4⟩ := weights q m true
  obtain ⟨w,w0,w1,w2,w3,w4⟩ := weights q m false
  obtain ⟨a,b,c,d,f⟩ := allowed
  obtain ⟨x₀,x₁,x₂,x₃,x₄⟩ := ok
  have a0 := flex_pair l h r w 0 1 rfl rfl (by decide) m.u
    (can_direct (b:=m.b) a) opt.a x₀ r0 w0
  have a1 := flex_pair l h r w 2 3 rfl rfl (by decide) m.v
    (can_direct (b:=m.a) b) opt.b x₁ r1 w1
  have a2 := flex_pair l h r w 4 5 rfl rfl (by decide) m.w
    (can_direct (b:=(m.a || m.b || m.d || m.e)) c) opt.c x₂ r2 w2
  have a3 := flex_pair l h r w 6 7 rfl rfl (by decide) m.x
    (can_direct (b:=false) d) opt.d x₃ r3 w3
  have a4 := flex_pair l h r w 8 9 rfl rfl (by decide) m.y
    (can_direct (b:=((m.a || m.b) && !m.d)) f) opt.e x₄ r4 w4
  apply ((((a0.add a1).add a2).add a3).add a4).pointwise
  intro z
  refine (ring_sum (fun i => outer p o r w i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (patch p o r w z) _

end
end HexMesh.Cone.Shell.Adaptive

