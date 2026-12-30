import Cone.BarAngle
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma shift_bars (v : Vista p o Ω) (d : Heading p o Ω) (b : LowBars p) :
    ∃ t, outside t o = outside p o ∧ Vista t o Ω ∧ Nonempty (Heading t o Ω) ∧
    CanAim t ∧ LowBars t ∧ (Bars p → Bars t) := by
  by_cases h : CanAim p
  · exact ⟨p,rfl,v,⟨d⟩,h,b,id⟩
  have u : ¬Flat p 1 := fun e => h (.inl e)
  have z : Flat p 0 := by by_contra z; exact h (.inr z)
  have y := not_blocked d v b z u
  have q := d.matchP
  obtain ⟨c,w,r,_⟩ := levels d.lvl
  have dh : Heading (quarter (quarter p)) o Ω :=
    ⟨v.turn.turn.pic,d.f.turn.turn,by change - -d.f.k ≤ 0; simpa using d.sign,d.l,
      ⟨c,d.lvl.d0,d.lvl.b0,r⟩,d.pos,
      ⟨q.c',q.d',q.a',q.b',q.z',q.w',q.x',q.y'⟩⟩
  exact ⟨_,v.turn.pic.quarter_eq.2.trans v.pic.quarter_eq.2,v.turn.turn,⟨dh⟩,
    .inr y,b.turn.turn,fun t => t.turn.turn⟩

lemma bar_zero (v : Vista p o Ω) (d : Heading p o Ω) (b : LowerPlan p o)
    (up : d.f.k = 0) (base : b.f.k = 0) (can : CanAim p) :
    Realizes 302 (outside p o) := by
  have ad := d.frame.good
  obtain ⟨α,pa,a⟩ := b.matched.w'.compare d.matchP.y'
  obtain ⟨β,pb,c⟩ := b.matched.x'.compare d.matchP.z'
  have x : 0 < wtW b α := mul_pos (add_pos zero_lt_one (mul_pos b.f.ha b.s.hu)) pa
  have y : 0 < wtX b β := mul_pos (add_pos zero_lt_one (mul_pos b.f.hd b.s.hu)) pb
  obtain ⟨h,ok⟩ := d.setup x y
  obtain ⟨L,z⟩ := h.enough
  have layer := h.layer z ad
  have inn := layer.inside ad
  obtain ⟨u,eq,val⟩ := h.follow z b d.frame
  obtain ⟨K,r⟩ := u.enough
  have layer₂ := bottom_layer u r inn
  have top : Same (turnBottom u K) 0 1 := topSame (u.preserves r (h.tune z))
  have mid := h.sync z b u eq val r pa a c ok
  have lower : Same (turnBottom u K) 6 7 := bottomSame (u.tune r)
  have axis := h.longitudinal z up
  have sec := axis.map (push u.n K) (pushed r.orig.1 u.ny) (pushed r.orig.1 u.light.nj)
    (pushed r.orig.1 u.light.ni) (pushed r.orig.1 u.nx)
    (pushed r.orig.1 u.light.nk) (pushed r.orig.1 u.nz)
  have w : Same (turnBottom u K) 2 3 := (long₁ _).mpr sec
  have k : u.f.k = 0 := by rw [eq];exact base
  have old := (motor_lens h z v.pic v.up)
  have f := old.view v
  have z' (i) := (flat_low u r f i).trans (old.flat v i)
  obtain ⟨x,l,t,g⟩ := aim (low_view u r f) (can.imp (z' 1).mpr (mt (z' 0).mp))
  obtain ⟨_,m⟩ := l.order
  have j := joined_all l m top mid lower g true true w (lower_axis u r k)
  rw [t] at j
  exact layer.combine ad (layer₂.combine inn j)

lemma bar_neg (v : Vista p o Ω) (d : Heading p o Ω) (b : LowerPlan p o)
    (up : d.f.k < 0) (base : b.f.k = 0) (can : CanAim p) :
    Realizes 403 (outside p o) := by
  obtain ⟨_,t⟩ := flow d v up b
  obtain ⟨_,s⟩ := t.view
  obtain ⟨_,l,e,g⟩ := aim s (t.can can)
  obtain ⟨_,h⟩ := l.order
  have j := joined_all l h t.top t.mid t.low g false true t.first (t.zero base)
  rw [e] at j
  exact t.wrap j
end
end HexMesh.Cone.Collar.Window
