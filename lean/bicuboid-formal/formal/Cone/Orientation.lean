import Cone.Sequence
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
The strict support test is sufficient to keep all incident triples
nonsingular. A continuous path inside the positive orthant transports
an orientation from the unit parameters. No minimum angle is assumed.
-/
namespace HexMesh.Cone
noncomputable section
open Set

def Supports (f : Walls) (v : Corner → Space) : Prop :=
  ∀ c s, if OnSide c s then val (inward f s) (v c) = 0 else 0 < val (inward f s) (v c)

namespace Supports
variable {f : Walls} {v : Corner → Space}
lemma zeroAt (h : Supports f v) {c : Corner} {i : Axis} {b : Bool}
    (e : testBit c i = b) : val (f i b) (v c) = 0 := by
  have g := h c (i,b)
  rw [if_pos (show OnSide c (i,b) from e)] at g
  cases b <;> simpa [inward] using g
lemma nonzeroAt (h : Supports f v) {c : Corner} {i : Axis} {b : Bool}
    (e : testBit c i ≠ b) : val (f i b) (v c) ≠ 0 := by
  have g := h c (i,b)
  rw [if_neg (show ¬OnSide c (i,b) from e)] at g
  cases b <;> simpa [inward] using g.ne'

private def edge (x y : Space) : Form := ⟨y 0-x 0,y 1-x 1,y 2-x 2,0⟩
private def diff (p : Form) (x y : Space) := val p y - val p x
private lemma product (p q r : Form) (x a b c : Space) :
    det3 p q r * det3 (edge x a) (edge x b) (edge x c) =
    det3 (⟨diff p x a,diff p x b,diff p x c,0⟩ : Form)
         ⟨diff q x a,diff q x b,diff q x c,0⟩
         ⟨diff r x a,diff r x b,diff r x c,0⟩ := by
  simp only [det3,edge,diff,val]
  ring

lemma jac_ne (h : Supports f v) (c : Corner) : jac f c ≠ 0 := by
  rcases c with ⟨i,j,k⟩
  let x := v (i,j,k)
  let a := v (!i,j,k)
  let b := v (i,!j,k)
  let d := v (i,j,!k)
  let p := f 0 i
  let q := f 1 j
  let r := f 2 k
  have pa : val p a ≠ 0 := h.nonzeroAt (show testBit (!i,j,k) 0 ≠ i by cases i <;> simp [testBit])
  have qb : val q b ≠ 0 := h.nonzeroAt (show testBit (i,!j,k) 1 ≠ j by cases j <;> simp [testBit])
  have rd : val r d ≠ 0 := h.nonzeroAt (show testBit (i,j,!k) 2 ≠ k by cases k <;> simp [testBit])
  have px : val p x = 0 := h.zeroAt (c:=(i,j,k)) (i:=0) rfl
  have pb : val p b = 0 := h.zeroAt (c:=(i,!j,k)) (i:=0) rfl
  have pd : val p d = 0 := h.zeroAt (c:=(i,j,!k)) (i:=0) rfl
  have qx : val q x = 0 := h.zeroAt (c:=(i,j,k)) (i:=1) rfl
  have qa : val q a = 0 := h.zeroAt (c:=(!i,j,k)) (i:=1) rfl
  have qd : val q d = 0 := h.zeroAt (c:=(i,j,!k)) (i:=1) rfl
  have rx : val r x = 0 := h.zeroAt (c:=(i,j,k)) (i:=2) rfl
  have ra : val r a = 0 := h.zeroAt (c:=(!i,j,k)) (i:=2) rfl
  have rb : val r b = 0 := h.zeroAt (c:=(i,!j,k)) (i:=2) rfl
  have e : det3 p q r * det3 (edge x a) (edge x b) (edge x d) ≠ 0 := by
    rw [product]
    simp [det3,diff,px,pb,pd,qx,qa,qd,rx,ra,rb,pa,qb,rd]
  exact left_ne_zero_of_mul e
end Supports

def Scale.path (a : Scale) (t : ℝ) : Scale :=
  ⟨(1-t)^2 + t^2*a.val,by
    by_cases ht : t=0
    · simp [ht]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero ht) a.pos)⟩
@[simp] lemma Scale.path_zero (a : Scale) : a.path 0 = .unit := by
  simp [Scale.path,Scale.unit]
@[simp] lemma Scale.path_one (a : Scale) : a.path 1 = a := by
  simp [Scale.path]

namespace Args
variable (u : Args)
def path (t : ℝ) : Args :=
  ⟨u.k.path t,u.s.path t,u.y.path t,u.n.path t,u.m.path t,u.j.path t,u.z.path t,u.t.path t⟩
@[simp] lemma path_zero : u.path 0 = unitArgs := by simp [path,unitArgs]
@[simp] lemma path_one : u.path 1 = u := by simp [path]

lemma continuous_eval (p : P) : Continuous (fun t => (u.path t).eval p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    simp only [eval]
    refine Continuous.add ?_ ih
    simp only [mon,factor,path,Scale.path]
    fun_prop

@[simp] lemma eval_unit (p : P) : unitArgs.eval p = Table.atOne p := by
  induction p with
  | nil => simp [eval,Table.atOne]
  | cons a p ih =>
    simp only [eval,ih]
    simp [mon,factor,unitArgs,Scale.unit,Table.atOne]

lemma sign (p : P) (nz : ∀ v : Args, v.eval p ≠ 0)
    (start : 0 < unitArgs.eval p) : 0 < u.eval p := by
  by_contra! h
  have e := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) (u.continuous_eval p).continuousOn
  obtain ⟨t,_,ht⟩ := e (show (0:ℝ) ∈ Icc ((u.path 1).eval p) ((u.path 0).eval p) by
    simpa [mem_Icc] using And.intro h start.le)
  exact nz _ ht
end Args
end
end HexMesh.Cone
