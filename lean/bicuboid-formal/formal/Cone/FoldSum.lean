import Cone.NetBound

/-! One hexahedron has two consecutive outer faces, not just one.
After removing it, the remaining surface has twelve quadrilaterals.
These six pairs need no assumptions about the shape of the remainder
other than the signed predicates used to realize their contributions. -/
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Marking
variable (m : Marking) (u : Cuts)
lemma half_page {a b c d : ℕ} (h : D (m.x a) (m.x b) (m.x c) (m.x d)) (z : Test) :
    m.page u c d a b z = m.page u a b c d z := by
  unfold page
  rw [h.rot.rotQ,h.rotQ];ring

lemma back_page {a b c d : ℕ} (h : D (m.x a) (m.x b) (m.x c) (m.x d)) (z : Test) :
    m.page u a d c b z = -m.page u a b c d z := by
  unfold page
  rw [h.flipQ];ring

lemma other_page {a b c d : ℕ} (h : D (m.x a) (m.x b) (m.x c) (m.x d)) (z : Test) :
    m.page u c b a d z = -m.page u a b c d z := by
  rw [m.half_page u h.flip,m.back_page u h]

def saddle (z : Test) :=
    (m.page u 3 2 1 0 z - m.page u 3 2 6 7 z) +
    (m.page u 6 5 1 2 z - m.page u 6 5 9 10 z) +
    (m.page u 4 0 1 5 z - m.page u 4 0 13 8 z) +
    (m.page u 9 8 4 5 z - m.page u 9 8 11 10 z) -
    (m.page u 11 7 6 10 z - m.page u 11 7 3 12 z) +
    (m.page u 13 12 3 0 z - m.page u 13 12 11 8 z)

abbrev bridge (σ : ℤ) := m.Cap σ 3 0 4 7 12 13 8 11

lemma complete {p : Positions} {o : Space} (ad : Admissible p o)
    (v : ∀ i : Shell.Id, m.x i.val = p i)
    (cap : m.bridge (sense p o 0)) {k : ℕ}
    (r : Realizes k (fun z => sense p o 0 * m.saddle u z)) :
    Realizes (1+k) (outside p o) := by
  have n := ad.2.1 0
  apply ((m.credit u n cap).add r).pointwise
  intro z
  rw [←m.closed u ad v z,ring_sum]
  norm_num [saddle,Charge,face,winding]
  have low := m.other_page u cap.low z
  have east := m.half_page u cap.cd.flip z
  have south := m.half_page u cap.ab z
  have side := m.back_page u cap.bc.rot z
  have top := m.other_page u cap.high.rot.rot.rot z
  have west := m.back_page u cap.da.rot.rot.rot z
  simp! only [low,east,south,side,top,west]
  ring!
end Marking

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Marking.complete
