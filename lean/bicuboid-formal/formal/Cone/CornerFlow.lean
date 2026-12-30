import Cone.CornerMesh
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


structure Flow (p q : Positions) (o : Space) (k : ℝ) : Prop where
  view : ∃ Ω, Vista q o Ω
  top : Same q 0 1
  mid : Same q 4 5
  low : Same q 6 7
  first : Advance q
  flat : ∀ i, Flat q i ↔ Flat p i
  neg : k < 0 → Last q
  zero : k = 0 → Same q 8 9
  wrap : ∀ {n}, Realizes n (outside q o) → Realizes (20+n) (outside p o)

lemma flow (d : Heading p o Ω) (v : Vista p o Ω) (lt : d.f.k < 0)
    (b : LowerPlan p o) : ∃ q, Flow p q o b.f.k := by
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
  have axis := h.ahead z lt
  have sec := axis.map (push u.n K) (pushed r.orig.1 u.ny) (pushed r.orig.1 u.light.nj)
    (pushed r.orig.1 u.light.ni) (pushed r.orig.1 u.nx)
    (pushed r.orig.1 u.light.nk) (pushed r.orig.1 u.nz)
  have t := motor_lens h z v.pic v.up
  have f := t.view v
  have ss : u.f.k = b.f.k := by rw [eq];rfl
  refine ⟨turnBottom u K,⟨_,low_view u r f⟩,top,mid,lower,sec,?_,?_,?_,?_⟩
  · intro i
    exact (flat_low u r f i).trans (t.flat v i)
  · intro k
    exact last_axis u r (ss.trans_lt k)
  · intro k
    exact lower_axis u r (ss.trans k)
  · intro n r
    rw [show 20+n=10+(10+n) by omega]
    exact layer.combine ad (layer₂.combine inn r)

lemma Flow.can {k : ℝ} (t : Flow p q o k) (r : CanAim p) : CanAim q :=
  r.imp (t.flat 1).mpr (mt (t.flat 0).mp)

lemma by_flow (d : Heading p o Ω) (v : Vista p o Ω) (b : LowerPlan p o)
    (r : CanAim p ∨ b.f.k ≤ 0) : ∃ n ≤ 512, Realizes n (outside p o) := by
  rcases d.sign.lt_or_eq with lt|eq
  case inr => exact ⟨419,by decide,d.oneAxis v.down eq⟩
  obtain ⟨_,t⟩ := flow d v lt b
  obtain ⟨_,s⟩ := t.view
  obtain ⟨n,hn,g⟩ := compress s t.top t.mid t.low t.first
    (r.imp t.can (fun e => e.lt_or_eq.imp t.neg t.zero))
  exact ⟨_,by omega,t.wrap g⟩

lemma by_both (d : Heading p o Ω) (v : Vista p o Ω) (b : LowerPlan p o)
    (r : CanAim p) (s : b.f.k ≤ 0) : ∃ n ≤ 504, Realizes n (outside p o) := by
  rcases d.sign.lt_or_eq with lt|eq
  case inr => exact ⟨419,by decide,d.oneAxis v.down eq⟩
  obtain ⟨_,t⟩ := flow d v lt b
  obtain ⟨_,u⟩ := t.view
  rcases s.lt_or_eq with w|w
  · obtain ⟨x,l,f,a⟩ := aim u (t.can r)
    obtain ⟨_,h⟩ := l.order
    have j := merged l h t.top t.mid t.low a t.first true (fun _ => last_lt (t.neg w) h)
    rw [f] at j
    exact ⟨504,le_rfl,t.wrap j⟩
  · exact ⟨419,by decide,t.wrap (project u.pic.good ⟨true,false,true,true,true⟩
      ⟨fun _ => t.top,by simp,fun _ => t.mid,fun _ => t.low,fun _ => t.zero w⟩)⟩
end
end HexMesh.Cone.Collar.Window
