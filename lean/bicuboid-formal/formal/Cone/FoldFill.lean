import Cone.FoldWeights

/-! Five ordinary pairs, one adjusted pair, and the two-face cap. -/
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

variable {x : ℕ → Space} {o : Space} {σ : ℤ} {p q : Positions}

def amount (tight : Bool) := 1 + (290 + Chart.price tight)

lemma Rows.residual (r : Rows x o σ) (nz : σ ≠ 0) (tight : Bool)
    (h : tight = true → r.f10.b < r.f11.b) :
    Realizes (290 + Chart.price tight) (fun z => σ * (board x o r.w).saddle off z) := by
  obtain ⟨a,b,c,d,e,f⟩ := r.weights
  have n := neg_ne_zero.mpr nz
  have i := r.f0.plain r.f1 rfl r.w nz r.m0 a.1 a.2
  have j := r.f2.plain r.f3 rfl r.w nz r.m2 b.1 b.2
  have k := r.f4.plain r.f5 rfl r.w nz r.m4 c.1 c.2
  have l := r.f6.plain r.f7 rfl r.w nz r.m6 d.1 d.2
  have t := r.f8.plain r.f9 (_root_.neg_neg _).symm r.w n r.m8 e.1 e.2
  have g := r.f11.raised r.f10 (_root_.neg_neg _).symm r.w n tight h f.1 f.2
  apply (((((i.add j).add k).add l).add t).add g).pointwise
  intro z
  unfold Marking.saddle
  ring

/-- The certificate contains only diagonal relations, signs and coordinates.
The residual apex need not agree with the center of the collar. -/
structure ReadyFold (q : Positions) (o : Space) (tight : Bool) where
  x : ℕ → Space
  apex : Space
  start : ∀ i : Shell.Id, x i.val = q i
  rows : Rows x apex (sense q o 0)
  cap : (board x apex rows.w).bridge (sense q o 0)
  direction : tight = true → rows.f10.b < rows.f11.b

theorem fill (ad : Admissible q o) {u : Bool} (m : ReadyFold q o u) :
    Realizes (amount u) (outside q o) :=
  (board m.x m.apex m.rows.w).complete off ad m.start m.cap
    (m.rows.residual (ad.2.1 0) u m.direction)

theorem layer {d : ℕ} {u : Bool} (path : Stack o d p q)
    (ad : Admissible p o) (m : ReadyFold q o u) :
    Realizes (10*d+amount u) (outside p o) := by
  induction path with
  | base => simpa only [Nat.mul_zero,zero_add] using fill ad m
  | @next j p t v h _ ih =>
    rw [show 10*(j+1)+amount u = 10 + (10*j+amount u) by omega]
    exact h.combine ad (ih (h.inside ad) m)

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.fill
