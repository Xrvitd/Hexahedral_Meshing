import Cone.Fork
namespace HexMesh.Cone.Shell
open Sweep Sweep.Equator Sweep.Params Collar Proj Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Adaptive
open Ratios
variable {p : Positions} {o : Space} {q : Face → Shape}

namespace Double
variable (ad : Admissible p o) (h : Ordered p o q) (r w : Id → Scale)

include ad h in
lemma half (i j : Face) (a : (face i).a = (face j).a) (b : (face i).b = (face j).b)
    (t : winding j = -winding i) (s : Same p i j)
    (red : (eqn q true i j .direct).Holds r)
    (blue : (eqn q false i j .direct).Holds w)
    {L : H} {k : Sweep.Cut}
    (d : Route (leaf q r w i).grid (leaf q r w j).grid L k) :
    ∀ᶠ e in tiny, Realizes (k.cost+13+(uncut.cost+13)+6)
     (fun z => outer p o r w i z + outer p o r w j z - sense p o i*(leaf q r w i).debit L e k z) := by
  have spin' : sense p o j = -sense p o i := by rw [ad.2.2 j,ad.2.2 i,t,neg_mul]
  have f := (leaf q r w i).common_dye (leaf q r w j) (congrArg r a) (congrArg w b)
    ((exact_test h i j).mp s) red blue
  obtain ⟨x,y,z⟩ := grid_eq h r w i j a b s
  have lift := d.travel (leaf q r w i).dye (ad.2.1 i) (spin h r w i)
    ((spin h r w j).trans spin') x y z (leaf q r w i).gridP (leaf q r w j).gridP
  filter_upwards [lift] with e u
  apply u.pointwise
  intro v
  rw [←boundary h r w i,←boundary h r w j,spin',←f]
  unfold score Sheet.debit
  ring

include h in
lemma debit_eq (L : H) (e : ℝ) (z : Test) :
    (leaf q r w 0).debit L e skip1 z = -(leaf q r w 4).debit L e skip2 z := by
  rw [Sheet.debit_first,Sheet.debit_second,_root_.neg_neg]
  simp only [leaf,h.c,h.b,h.d,h.apex]
  rfl

include ad h in
theorem merged (top : Same p 0 1) (mid : Same p 4 5)
    (r0 : (eqn q true 0 1 .direct).Holds r) (w0 : (eqn q false 0 1 .direct).Holds w)
    (r2 : (eqn q true 4 5 .direct).Holds r) (w2 : (eqn q false 4 5 .direct).Holds w)
    (g : OpenRay p o) :
    Realizes 108 (fun z => (outer p o r w 0 z + outer p o r w 1 z) +
      (outer p o r w 4 z + outer p o r w 5 z)) := by
  obtain ⟨L,u,v⟩ := both ad h r w top g
  have left := half ad h r w 0 1 rfl rfl (by decide) top r0 w0 u
  have right := half ad h r w 4 5 rfl rfl (by decide) mid r2 w2 v
  obtain ⟨e,a,b⟩ := (left.and right).exists
  apply (a.add b).pointwise
  intro z
  rw [debit_eq h r w,ad.2.2 4,show winding 4 = 1 by decide,one_mul]
  ring
end Double
end Adaptive
end
end HexMesh.Cone.Shell
#print axioms HexMesh.Cone.Shell.Adaptive.Double.merged
