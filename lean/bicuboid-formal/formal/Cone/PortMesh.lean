import Cone.PortJoin
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}

open Params Ratios Adaptive.Double
variable {w : Face → Shape}


theorem two_joints (v : Vista p o Ω) (top : Same p 0 1) (mid : Same p 4 5)
    (low : Same p 6 7) (a : Advance p) (r : CanAim p) :
    Realizes 484 (outside p o) := by
  obtain ⟨n,l,m,g⟩ := guides v low
  obtain ⟨x,ad,out,ray,pn,pl,pm,y⟩ := double_aim v g r
  obtain ⟨w,h⟩ := ad.order
  obtain ⟨u,r0,r1,r2,r3,r4⟩ := weights w ⟨true,false,true,true,false⟩ true
  obtain ⟨t,w0,w1,w2,w3,w4⟩ := weights w ⟨true,false,true,true,false⟩ false
  have fused := Double.merged ad h u t top mid r0 w0 r2 w2 ray
  have a1 := flex_pair ad h u t 2 3 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => advance_lt a h) r1 w1
  have half := port_join v low g pn pl pm y ad h u t r3 w3 r4 w4
  rw [←out]
  apply ((fused.add a1).add half).pointwise
  intro z
  rw [add_right_comm (outer p x u t 0 z + outer p x u t 1 z) (outer p x u t 4 z + outer p x u t 5 z),
    ←add_assoc _ (outer p x u t 6 z + outer p x u t 7 z)]
  refine (ring_sum (fun i => outer p x u t i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p x = fun i => winding i * sense p x 0 from funext (ad.2.2)]
  exact telescope (footprint p z) (Shell.Adaptive.patch p x u t z) _

lemma both_open (d : Heading p o Ω) (v : Vista p o Ω) (can : CanAim p) :
    ∃ n ≤ 504, Realizes n (outside p o) := by
  obtain ⟨b⟩ := lowerPlan v.pic.lower v.down v.pic.good v.pic.points
  rcases d.sign.lt_or_eq with lt|eq
  case inr => exact ⟨419,by decide,d.oneAxis v.down eq⟩
  obtain ⟨_,f⟩ := flow d v lt b
  obtain ⟨_,k⟩ := f.view
  exact ⟨504,le_rfl,f.wrap (two_joints k f.top f.mid f.low f.first (f.can can))⟩

lemma either_end (d : Heading p o Ω) (v : Vista p o Ω) :
    ∃ n ≤ 504, Realizes n (outside p o) := by
  by_cases h : CanAim p
  · exact both_open d v h
  obtain ⟨b⟩ := lowerPlan v.pic.lower v.down v.pic.good v.pic.points
  rcases lt_or_ge 0 b.f.k with s|s
  · rw [←v.pic.swapEnds_eq.2,←v.swap.pic.quarter_eq.2]
    exact both_open (opposite v b s) v.swap.turn (swap_turn p h)
  have u : ¬Flat p 1 := fun e => h (.inl e)
  have z : Flat p 0 := by by_contra z; exact h (.inr z)
  have y := skew_free d v b s z u
  have q := d.matchP
  obtain ⟨c,w,r,_⟩ := levels d.lvl
  have dh : Heading (quarter (quarter p)) o Ω :=
    ⟨v.turn.turn.pic,d.f.turn.turn,by change - -d.f.k ≤ 0; simpa using d.sign,d.l,
      ⟨c,d.lvl.d0,d.lvl.b0,r⟩,d.pos,
      ⟨q.c',q.d',q.a',q.b',q.z',q.w',q.x',q.y'⟩⟩
  rw [←v.pic.quarter_eq.2,←v.turn.pic.quarter_eq.2]
  exact both_open dh v.turn.turn (.inr y)

end
end HexMesh.Cone.Collar.Window
#print axioms HexMesh.Cone.Collar.Window.two_joints
#print axioms HexMesh.Cone.Collar.Window.either_end
