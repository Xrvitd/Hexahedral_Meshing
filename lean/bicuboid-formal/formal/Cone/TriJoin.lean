import Cone.TriLights

namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Trident Redraw
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH}
open Ratios Adaptive.Double
variable {w : Face → Shape}

open Trident
lemma tridentStitch (low : Same p 6 7) (h : Ordered p x w) (r t : Shell.Id → Scale)
    (r6 : (eqn w true 6 7 .direct).Holds r) (t6 : (eqn w false 6 7 .direct).Holds t)
    (t8 : (eqn w false 8 9 .forward).Holds t) :
    Stitch (leaf w r t 6).grid (leaf w r t 7).grid (leaf w r t 9).grid
      (leaf w r t 6).dye ((leaf w r t 8).params (leaf w r t 9)) := by
  let a := leaf w r t 6
  let b := leaf w r t 7
  let z := leaf w r t 8
  let f := leaf w r t 9
  have col : a.dye=b.dye := a.common_dye b rfl rfl ((exact_test h 6 7).mp low) r6 t6
  have hd : z.k.val • f.axes.d = f.wd.val • hom f.D := by
    change (z.wb.val/(z.ra.val*z.b)) • ((f.ra.val*f.d) • hom f.D) = _
    have h0 : f.wd.val = z.wb.val * (f.d/z.b) := t8
    rw [h0,show f.ra=z.ra from rfl,smul_smul]
    congr 1
    have t := z.hb;have u := z.ra.pos
    field_simp
  change Stitch a.grid b.grid f.grid a.dye (z.params f)
  constructor
  · change a.y.val • a.grid.c=f.axes.a
    rw [a.shadeC]
    simp only [a,f,Sheet.axes,leaf,h.a,h.c]
    rfl
  · change a.k.val • a.axes.b=z.k.val • f.axes.d
    rw [a.right,hd]
    simp only [a,f,leaf,h.b,h.d]
    rfl
  · rw [col]
    change b.y.val • b.grid.c=f.y.val • f.grid.c
    rw [b.shadeC,f.shadeC]
    simp only [b,f,leaf,h.c]
    rfl

theorem tridentJoin (v : Vista p o Ω) (low : Same p 6 7)
    (y : LitAt p Ω o x) (ad : Admissible p x)
    (h : Ordered p x w) (r t : Shell.Id → Scale)
    (r6 : (eqn w true 6 7 .direct).Holds r) (t6 : (eqn w false 6 7 .direct).Holds t)
    (r8 : (eqn w true 8 9 .forward).Holds r) (t8 : (eqn w false 8 9 .forward).Holds t) :
    Realizes 209 (fun z => (outer p x r t 6 z + outer p x r t 7 z) +
      (outer p x r t 8 z + outer p x r t 9 z)) := by
  obtain ⟨a0,eq,g⟩ := tridentInput v low y ad h r t
  obtain ⟨q,eq'⟩ := tune a0
  subst a0
  have st := tridentStitch low h r t r6 t6 t8
  have nz : orient (w 9).A (w 9).B (w 9).D (w 9).O ≠ 0 := by
    rw [h.a,h.b,h.d,h.apex];exact nzJ (ad.2.1 9)
  have s7 : sense p x 7 = -sense p x 6 := by
    rw [ad.2.2 7,ad.2.2 6,show winding 7= -winding 6 by decide,neg_mul]
  have s8 : sense p x 8 = sense p x 6 := by
    rw [ad.2.2 8,ad.2.2 6,show winding 8= winding 6 by decide]
  have s9 : sense p x 9 = -sense p x 6 := by
    rw [ad.2.2 9,ad.2.2 6,show winding 9= -winding 6 by decide,neg_mul]
  have z := q.solve g st eq.symm (ad.2.1 6) (leaf w r t 6).gridP (leaf w r t 7).gridP
    (leaf w r t 8).gridP ((leaf w r t 9).solid nz) (Double.spin h r t 6)
    ((Double.spin h r t 7).trans s7) ((Double.spin h r t 8).trans s8) ((Double.spin h r t 9).trans s9)
  have co := (leaf w r t 6).common_dye (leaf w r t 7) rfl rfl ((exact_test h 6 7).mp low) r6 t6
  have ab : (leaf w r t 8).B=(leaf w r t 9).B := by simp only [leaf,h.b];rfl
  apply z.pointwise
  intro e
  rw [←Double.boundary h r t 6,←Double.boundary h r t 7,←Double.boundary h r t 8,
      ←Double.boundary h r t 9,s7,s8,s9,←co,←(leaf w r t 8).tint (leaf w r t 9) r8,
      show Trident.base (leaf w r t 9).grid=(leaf w r t 9).axes from rfl,
      (leaf w r t 8).second (leaf w r t 9) e rfl rfl ab t8,(leaf w r t 9).disk_grid]
  ring

end
end HexMesh.Cone.Collar.Window

