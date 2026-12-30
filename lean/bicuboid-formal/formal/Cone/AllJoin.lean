import Cone.CornerBound
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


open Ratios
variable {w : Face → Shape}

lemma joined_all (l : Admissible p o) (h : Ordered p o w)
    (top : Same p 0 1) (mid : Same p 4 5) (low : Same p 6 7)
    (g : OpenRay p o) (d e : Bool)
    (a : if d then Same p 2 3 else Advance p)
    (b : if e then Same p 8 9 else Last p) :
    Realizes (108 + (if !d then 159 else (select d true).size) + 58 +
      (if !e then 159 else (select e false).size)) (outside p o) := by
  obtain ⟨x,r0,r1,r2,r3,r4⟩ := weights w ⟨true,d,true,true,e⟩ true
  obtain ⟨y,w0,w1,w2,w3,w4⟩ := weights w ⟨true,d,true,true,e⟩ false
  have fused := Double.merged l h x y top mid r0 w0 r2 w2 g
  have a1 := flex_pair l h x y 2 3 rfl rfl (by decide) (select d true)
    (by cases d; exact fun z => (by cases z);exact fun _ => a) (!d)
    (by cases d; exact fun _ => advance_lt a h; exact fun z => by cases z) r1 w1
  have a3 := flex_pair l h x y 6 7 rfl rfl (by decide) .direct
    (fun _ => low) false (by intro t;cases t) r3 w3
  have a4 := flex_pair l h x y 8 9 rfl rfl (by decide) (select e false)
    (by cases e; exact fun z => (by cases z);exact fun _ => b) (!e)
    (by cases e; exact fun _ => last_lt b h; exact fun z => by cases z) r4 w4
  apply (((fused.add a1).add a3).add a4).pointwise
  intro z
  rw [add_right_comm (outer p o x y 0 z + outer p o x y 1 z) (outer p o x y 4 z + outer p o x y 5 z)]
  refine (ring_sum (fun i => outer p o x y i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (Shell.Adaptive.patch p o x y z) _

end
end HexMesh.Cone.Collar.Window
