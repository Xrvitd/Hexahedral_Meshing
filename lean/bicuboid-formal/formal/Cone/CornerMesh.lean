import Cone.LastAxis
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


open Ratios
variable {w : Face → Shape}

lemma merged (l : Admissible p o) (h : Ordered p o w)
    (top : Same p 0 1) (mid : Same p 4 5) (low : Same p 6 7)
    (g : OpenRay p o) (a : Advance p) (k : Bool) (u : Better w 8 9 .forward k) :
    Realizes (325 + if k then 159 else 167) (outside p o) := by
  obtain ⟨x,r0,r1,r2,r3,r4⟩ := weights w ⟨true,false,true,true,false⟩ true
  obtain ⟨y,w0,w1,w2,w3,w4⟩ := weights w ⟨true,false,true,true,false⟩ false
  have fused := Double.merged l h x y top mid r0 w0 r2 w2 g
  have a1 := flex_pair l h x y 2 3 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => advance_lt a h) r1 w1
  have a3 := flex_pair l h x y 6 7 rfl rfl (by decide) .direct
    (fun _ => low) false (by intro t;cases t) r3 w3
  have a4 := flex_pair l h x y 8 9 rfl rfl (by decide) .forward
    (by intro t;cases t) k u r4 w4
  apply (((fused.add a1).add a3).add a4).pointwise
  intro z
  rw [add_right_comm (outer p o x y 0 z + outer p o x y 1 z) (outer p o x y 4 z + outer p o x y 5 z)]
  refine (ring_sum (fun i => outer p o x y i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p o = fun i => winding i * sense p o 0 from funext (l.2.2)]
  exact telescope (footprint p z) (Shell.Adaptive.patch p o x y z) _

lemma compress (h : Vista p o Ω) (top : Same p 0 1) (mid : Same p 4 5)
    (low : Same p 6 7) (a : Advance p) (ok : CanAim p ∨ Last p ∨ Same p 8 9) :
    ∃ i ≤ 492, Realizes i (outside p o) := by
  rcases ok with g|g|g
  · obtain ⟨x,l,t,f⟩ := aim h g
    obtain ⟨w,b⟩ := l.order
    rw [←t]
    exact ⟨492,le_rfl,merged l b top mid low f a false (by intro t; cases t)⟩
  · obtain ⟨w,b⟩ := h.pic.good.order
    exact ⟨492,le_rfl,dispatch h.pic.good b ⟨true,false,true,true,false⟩
      ⟨fun _ => top,by simp,fun _ => mid,fun _ => low,by simp⟩ ⟨false,true,false,false,true⟩
      ⟨(by intro t;cases t),fun _ => advance_lt a b,(by intro t;cases t),(by intro t;cases t),
       fun _ => last_lt g b⟩⟩
  · exact ⟨399,by decide,project h.pic.good ⟨true,false,true,true,true⟩
      ⟨fun _ => top,by simp,fun _ => mid,fun _ => low,fun _ => g⟩⟩
end
end HexMesh.Cone.Collar.Window
