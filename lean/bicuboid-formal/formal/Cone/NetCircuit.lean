import Cone.NetPair
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

def tiltedCost (u : Cuts) (a b y x c d e f g h : ℕ) :=
    count u a b y x f e + count u c g f b h d + count u h e f g a d + 1

namespace Marking
variable (m : Marking) (u : Cuts)

structure Elbow (σ : ℤ) (a b y x c d e f g h : ℕ) : Prop where
  front : m.connect u (-σ) a b y x f e
  side : m.connect u σ c g f b h d
  top : m.connect u σ h e f g a d
  cap : m.Cap σ a b c d e f g h

lemma tilt {a b y x c d e f g h : ℕ} {σ : ℤ} (nz : σ ≠ 0)
    (p : m.Elbow u σ a b y x c d e f g h) :
    Realizes (tiltedCost u a b y x c d e f g h) (fun z =>
      σ * (m.page u a b c d z - m.page u a b y x z)) := by
  have front := m.bound u (neg_ne_zero.mpr nz) p.front
  have side := m.bound u nz p.side
  have top := m.bound u nz p.top
  apply (((front.add side).add top).add (m.credit u nz p.cap)).pointwise
  intro z
  ring

/-- Nine swept pairs and two cap cells. The positions may be obtained
in any way. Nothing in the proof requires a numerical optimizer. -/
structure Circuit (p : Positions) (o : Space) : Prop where
  boundary : ∀ i : Shell.Id, m.x i.val = p i
  roof : m.connect u (sense p o 0) 3 2 1 0 6 7
  upper : m.Elbow u (sense p o 0) 4 0 3 7 1 5 12 13 14 15
  waist : m.connect u (sense p o 0) 6 5 1 2 9 10
  floor : m.connect u (-sense p o 0) 9 8 11 10 4 5
  lower : m.Elbow u (sense p o 0) 11 7 6 10 4 8 16 17 18 19

def total (k : Cuts) :=
  count k 3 2 1 0 6 7 + tiltedCost k 4 0 3 7 1 5 12 13 14 15 +
  count k 6 5 1 2 9 10 + count k 9 8 11 10 4 5 +
  tiltedCost k 11 7 6 10 4 8 16 17 18 19

theorem circuit {p : Positions} {o : Space} (ad : Admissible p o)
    (b : m.Circuit u p o) : Realizes (total u) (outside p o) := by
  have nz := ad.2.1 0
  have h0 := m.bound u nz b.roof
  have h1 := m.tilt u nz b.upper
  have h2 := m.bound u nz b.waist
  have h3 := m.bound u (neg_ne_zero.mpr nz) b.floor
  have h4 := m.tilt u nz b.lower
  apply ((((h0.add h1).add h2).add h3).add h4).pointwise
  intro z
  rw [←m.closed u ad b.boundary z,ring_sum]
  simp only [Charge,winding,face]
  ring!
end Marking

/-- Red index first. The sixth seam joins the two ends via edge YX. -/
def six : Cuts := fun i j =>
  (i == 1 && j == 2) || (i == 4 && j == 12) || (i == 13 && j == 14) ||
  (i == 11 && j == 10) || (i == 17 && j == 18) || (i == 6 && j == 7)

lemma six_total : Marking.total six = 476 := by decide

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Marking.circuit

