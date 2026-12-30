import Cone.PlainCore.Ports
import Cone.PlainCore.Checked
import Cone.Ready

/-!
The full 117-cell insert. All three 58-cell projections in the 175-cell case
are left intact. The two cases have exactly the same interface contract.
-/
namespace HexMesh.Cone
noncomputable section
open Pattern
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

namespace PlainCore
lemma inside : ∀ i : table.Id, ∀ c : Corner, Table.standard (table.v i c) := by decide +kernel
theorem fill (p : Axes) (u : Args) (hp : p.Solid) :
    Realizes 117 (fun e => p.turn * (p.coreCover u e - (p.front u).rim u e)) := by
  apply (Realizes.of_table valid (Table.safe_standard u valid inside hp) scanned).pointwise
  intro e
  rw [Axes.spin]
  congr 1
  simp only [core,Pattern.split,singleton,read_tri,read_disk,Pattern.mul,Pattern.add,
    k,m,z,Args.one_code,Args.factor_2,Args.factor_11,Args.factor_17,E,F,P0,Pattern.atA,
    Pattern.atB,Pattern.atC,Pattern.atD,Pattern.atO,Axes.apply_chart,Axes.pointA,Axes.pointB,
    Axes.pointC,Axes.pointD,Axes.pointO,Axes.coreCover,Axes.rim,Axes.frontC]
  simp only [Axes.front,Axes.pole]; ring
end PlainCore


namespace Axes
variable {p q : Axes}
/-- One tilted block and three joint projections. -/
theorem pairedFull (hp : p.Solid) (hq : q.Solid) (u : Args)
    (ha : p.a = q.a) (hb : p.b = u.m.val • q.b) (ho : p.o = q.o) (ht : q.turn = -p.turn) :
    Realizes 175 (fun e => p.turn * p.rim u e + q.turn * q.coreCover u e) := by
  have j : Hinge p (q.front u) := ⟨ha,hb,ho,by rw [frontTurn,ht]⟩
  apply ((cross hp (q.frontSolid u hq) j u).add (PlainCore.fill q u hq)).pointwise
  intro e
  rw [frontTurn]
  ring
end Axes
end
end HexMesh.Cone

namespace HexMesh.Cone.Shell
open Set Proj
noncomputable section
namespace Sheet
variable (p r : Sheet)
theorem jointFull (np : orient p.A p.B p.D p.O ≠ 0) (nr : orient r.A r.B r.D r.O ≠ 0)
    (ha : p.A = r.A) (hb : p.B = r.B) (ho : p.O = r.O)
    (a : p.ra = r.ra) (b : p.wb = r.wb)
    (hr : p.ra.val = p.rc.val * (p.b/r.b/p.c))
    (hw : r.wd.val = p.wb.val * (r.d/p.b))
    (s : sgn (orient r.A r.B r.D r.O) = -sgn (orient p.A p.B p.D p.O)) :
    Realizes 175 (fun e => sgn (orient p.A p.B p.D p.O) * p.boundary e +
      sgn (orient r.A r.B r.D r.O) * r.boundary e) := by
  have h1 : p.axes.a = r.axes.a := by simp only [axes,a,ha]
  have h2 : p.axes.o = r.axes.o := congrArg hom ho
  have h3 : r.axes.turn = -p.axes.turn := by rw [p.spin,r.spin,s]
  apply (Axes.pairedFull (p.solid np) (r.solid nr) (p.params r) h1 (p.common r a hb) h2 h3).pointwise
  intro e
  rw [p.spin,r.spin,p.first r e hr,p.second r e a b hb hw]
end Sheet
end
end HexMesh.Cone.Shell

namespace HexMesh.Cone.Shell.Adaptive.Plain
open Ratios HexMesh.Cone.Collar
noncomputable section
variable {p : Positions} {o : Space} {q : Face → Shape}
def cost : Mode → ℕ
  | .direct => 58
  | _ => 175

def fee (go : Bool) : ℕ := if go then 58 else 175
def count (m : Mask) : ℕ := fee m.a + fee m.b + fee m.c + fee m.d + fee m.e
lemma price (d t : Bool) : cost (select d t) = fee d := by cases d <;> cases t <;> rfl

private lemma inner_pair (l : Admissible p o) (h : Ordered p o q)
    (r w : Id → Scale) (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i) (m : Mode) (ok : m = .direct → Same p i j)
    (red : (eqn q true i j m).Holds r) (blue : (eqn q false i j m).Holds w) :
    Realizes (cost m) (fun z => outer p o r w i z + outer p o r w j z) := by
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
    apply ((leaf q r w i).jointFull (leaf q r w j) (nz i) (nz j) ai bi oi
      (congrArg r a) (congrArg w b) red blue spin).pointwise
    intro z
    rw [boundary,boundary]
  | reverse =>
    apply ((leaf q r w j).jointFull (leaf q r w i) (nz j) (nz i) ai.symm bi.symm oi.symm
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
    (m : Mask) (allowed : m.Allowed p) : Realizes (count m) (outside p o) := by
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
end HexMesh.Cone.Shell.Adaptive.Plain

#print axioms HexMesh.Cone.PlainCore.fill
#print axioms HexMesh.Cone.Axes.pairedFull
#print axioms HexMesh.Cone.Shell.Adaptive.Plain.project
