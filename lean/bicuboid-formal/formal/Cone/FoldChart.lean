import Cone.FoldSum
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

abbrev W := ℕ → Scale
def off : Cuts := fun _ _ => false
def board (x : ℕ → Space) (o : Space) (w : W) : Marking :=
  ⟨x,fun i => (w i).val • hom (x i),fun _ _ => 0,hom o,fun _ _ => 0⟩

/-- One planar quad with its positive diagonal equation, point labels
and orientation at the common interior point of the residual surface. -/
structure Chart (x : ℕ → Space) (o : Space) (σ : ℤ) (aa bb cc dd : ℕ) extends Shape where
  xa : A = x aa
  xb : B = x bb
  xc : C = x cc
  xd : D = x dd
  xo : O = o
  spin : J A B D O = σ

variable {x : ℕ → Space} {o : Space} {σ : ℤ} {a b c d y t : ℕ}

namespace Chart

def sheet (q : Chart x o σ a b c d) (w : W) : Sheet :=
  ⟨q.toShape,w a,w c,w b,w d⟩

lemma face_eq (q : Chart x o σ a b c d) (w : W) (z : Test) :
    (q.sheet w).boundary z =
    (board x o w).page off a b c d z + (board x o w).sides a b z := by
  simp only [Sheet.boundary,sheet,Marking.page,Marking.tab,Marking.sides,board,off,
    q.xa,q.xb,q.xc,q.xd,q.xo,Bool.false_eq_true,if_false]
  ring

lemma plain (p : Chart x o σ a b c d) {τ : ℤ} (q : Chart x o τ a b y t) (opp : τ = -σ) (w : W)
    (nz : σ ≠ 0) (same : p.b = q.b)
    (r : (w y).val = (w c).val * (q.c/p.c))
    (s : (w t).val = (w d).val * (q.d/p.d)) :
    Realizes 58 (fun z => σ * ((board x o w).page off a b c d z -
      (board x o w).page off a b y t z)) := by
  have np := nzJ (show J p.A p.B p.D p.O ≠ 0 by rw [p.spin];exact nz)
  have nq := nzJ (show J q.A q.B q.D q.O ≠ 0 by rw [q.spin,opp];exact neg_ne_zero.mpr nz)
  have ss : J q.A q.B q.D q.O = -J p.A p.B p.D p.O := by rw [p.spin,q.spin,opp]
  apply ((p.sheet w).straight (q.sheet w) np nq (p.xa.trans q.xa.symm)
    (p.xb.trans q.xb.symm) (p.xo.trans q.xo.symm) rfl rfl same r s ss).pointwise
  intro z
  rw [p.face_eq,q.face_eq]
  change J p.A p.B p.D p.O * _ + J q.A q.B q.D q.O * _ = _
  rw [p.spin,q.spin,opp];ring

def price (tight : Bool) := if tight then 159 else 167

lemma raised (p : Chart x o σ a b c d) {τ : ℤ} (q : Chart x o τ a b y t) (opp : τ = -σ) (w : W)
    (nz : σ ≠ 0) (tight : Bool) (big : tight = true → q.b < p.b)
    (r : (w a).val = (w c).val * (p.b/q.b/p.c))
    (s : (w t).val = (w b).val * (q.d/p.b)) :
    Realizes (price tight) (fun z => σ * ((board x o w).page off a b c d z -
      (board x o w).page off a b y t z)) := by
  have np := nzJ (show J p.A p.B p.D p.O ≠ 0 by rw [p.spin];exact nz)
  have nq := nzJ (show J q.A q.B q.D q.O ≠ 0 by rw [q.spin,opp];exact neg_ne_zero.mpr nz)
  have ss : J q.A q.B q.D q.O = -J p.A p.B p.D p.O := by rw [p.spin,q.spin,opp]
  have h : Realizes (price tight) (fun z => J p.A p.B p.D p.O * (p.sheet w).boundary z +
        J q.A q.B q.D q.O * (q.sheet w).boundary z) := by
    cases tight
    · exact (p.sheet w).joint (q.sheet w) np nq (p.xa.trans q.xa.symm)
        (p.xb.trans q.xb.symm) (p.xo.trans q.xo.symm) rfl rfl r s ss
    exact (p.sheet w).tight (q.sheet w) (big rfl) np nq (p.xa.trans q.xa.symm)
      (p.xb.trans q.xb.symm) (p.xo.trans q.xo.symm) rfl rfl r s ss
  apply h.pointwise
  intro z
  rw [p.face_eq,q.face_eq,p.spin,q.spin,opp];ring
end Chart

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Chart.raised
