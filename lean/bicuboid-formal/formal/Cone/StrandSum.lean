import Cone.PoleOrbit
/-! Two opposite hinges. Seven ordinary pairs remain. The attached
blocks need neither special symmetry nor an order on the two split ratios. -/
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Marking
variable (m : Marking) (u : Cuts)

structure StrandCircuit (p : Positions) (o : Space) : Prop where
  boundary : ∀ i : Shell.Id, m.x i.val = p i
  first : m.bridge (sense p o 0)
  second : m.Cap (sense p o 0) 1 2 6 5 14 15 10 9
  arm0 : m.connect u (-sense p o 0) 3 0 1 2 13 12
  arm1 : m.connect u (sense p o 0) 9 10 11 8 15 14
  arm2 : m.connect u (sense p o 0) 6 2 3 7 15 10
  arm3 : m.connect u (sense p o 0) 4 5 9 8 1 0
  arm4 : m.connect u (-sense p o 0) 13 8 4 0 11 12
  arm5 : m.connect u (sense p o 0) 11 7 3 12 6 10
  arm6 : m.connect u (sense p o 0) 1 14 9 5 15 2

def strandCount (k : Cuts) :=
  1 + (1 + (count k 3 0 1 2 13 12 +
       count k 9 10 11 8 15 14 +
       count k 6 2 3 7 15 10 +
       count k 4 5 9 8 1 0 +
       count k 13 8 4 0 11 12 +
       count k 11 7 3 12 6 10 +
       count k 1 14 9 5 15 2))

lemma strandCircuit {p : Positions} {o : Space} (ad : Admissible p o)
    (b : m.StrandCircuit u p o) : Realizes (strandCount u) (outside p o) := by
  have nz := ad.2.1 0
  have c := b.second
  have a := b.first
  have h0 := m.bound u (neg_ne_zero.mpr nz) b.arm0
  have h1 := m.bound u nz b.arm1
  have h2 := m.bound u nz b.arm2
  have h3 := m.bound u nz b.arm3
  have h4 := m.bound u (neg_ne_zero.mpr nz) b.arm4
  have h5 := m.bound u nz b.arm5
  have h6 := m.bound u nz b.arm6
  apply m.complete u ad b.boundary b.first
  apply ((m.credit u nz c).add ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6)).pointwise
  intro z
  have d : ∀ i : Face, D (m.x (face i).a.val) (m.x (face i).b.val)
      (m.x (face i).c.val) (m.x (face i).d.val) := by
    intro i
    simp only [b.boundary]
    exact ad.1 i
  have p0 := m.back_page u (d 0) z
  have p1 := m.other_page u (d 1) z
  have p2 := m.back_page u (d 2) z
  have p6 := m.back_page u (d 6) z
  have p7 := m.half_page u (d 7) z
  norm_num [face] at p0 p1 p2 p6 p7
  have p8 := m.half_page u a.ab z
  have p9 := m.half_page u a.bc.rot.flip z
  have p10 := m.back_page u a.high.rot z
  have p11 := m.half_page u c.low z
  have p12 := m.back_page u c.high.rot.rot.rot z
  have p13 := m.back_page u c.ab z
  have p14 := m.back_page u c.bc.rot z
  have p15 := m.back_page u c.cd z
  have p16 := m.other_page u c.da.rot z
  simp only [saddle,p0,p1,p2,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16]
  ring
end Marking

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Marking.strandCircuit
