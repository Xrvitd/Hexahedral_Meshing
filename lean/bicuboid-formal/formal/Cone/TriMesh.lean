import Cone.TriJoin

namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Trident Redraw
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH}
open Sweep.Equator
open Ratios Adaptive.Double
variable {w : Face → Shape}
lemma aimLit (a : Vista p o Ω) (h : CanAim p) :
    ∃ x, Admissible p x ∧ outside p x = outside p o ∧ OpenRay p x ∧ LitAt p Ω o x := by
  by_cases v : Flat p 1
  · exact ⟨o,a.pic.good,rfl,flat_ray a v,fun i => by
      obtain ⟨f,s⟩ := a.pic.support i
      exact ⟨f,s,s.pos⟩⟩
  let b := hom (p 10) + hom (p 2)
  let w := -hom (p 6)
  let X (t : ℝ) := b + t • w
  choose f k using a.pic.support
  have all : ∀ᶠ e in tiny, ∀ i, 0 < f i (X e) := by
    apply eventually_all.mpr
    intro i
    simp only [X,map_add,map_smul,smul_eq_mul]
    exact small_linear (sum_light a (h.resolve_left v) v i (k i)) _
  have ok : ∀ᶠ e in tiny, 0 < X e 3 :=
    small_linear (show 0 < b 3 from add_pos zero_lt_one zero_lt_one) (w 3)
  obtain ⟨t,pt,px,q⟩ := (small_pos.and (ok.and all)).exists
  have r : Rep (X t) (dropH (X t)) := ⟨px,rfl⟩
  obtain ⟨l,u⟩ := same_origin a.pic fun i => ⟨_,k i,r.from_pos (q i)⟩
  have g : Clear (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10)) (X t) := by
    refine ⟨t,0,1,1,pt,le_rfl,zero_lt_one,zero_le_one,?_⟩
    simp only [X,b,w,zero_smul,neg_smul,one_smul,smul_neg]
    abel
  exact ⟨_,l,u,g.reframe (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) r
    (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _),fun i => ⟨_,k i,r.from_pos (q i)⟩⟩



theorem triCore (v : Vista p o Ω) (top : Same p 0 1) (mid : Same p 4 5)
    (low : Same p 6 7) (a : Advance p) (r : CanAim p) :
    Realizes 476 (outside p o) := by
  obtain ⟨x,ad,out,ray,y⟩ := aimLit v r
  obtain ⟨w,h⟩ := ad.order
  obtain ⟨u,r0,r1,r2,r3,r4⟩ := weights w ⟨true,false,true,true,false⟩ true
  obtain ⟨t,w0,w1,w2,w3,w4⟩ := weights w ⟨true,false,true,true,false⟩ false
  have fused := Double.merged ad h u t top mid r0 w0 r2 w2 ray
  have a1 := flex_pair ad h u t 2 3 rfl rfl (by decide) .reverse
    (by intro t;cases t) true (fun _ => advance_lt a h) r1 w1
  have half := tridentJoin v low y ad h u t r3 w3 r4 w4
  rw [←out]
  apply ((fused.add a1).add half).pointwise
  intro z
  rw [add_right_comm (outer p x u t 0 z + outer p x u t 1 z) (outer p x u t 4 z + outer p x u t 5 z),
    ←add_assoc _ (outer p x u t 6 z + outer p x u t 7 z)]
  refine (ring_sum (fun i => outer p x u t i z)).symm.trans ?_
  unfold outer outside
  rw [show sense p x = fun i => winding i * sense p x 0 from funext (ad.2.2)]
  exact telescope (footprint p z) (Shell.Adaptive.patch p x u t z) _

lemma triOpen (d : Heading p o Ω) (v : Vista p o Ω) (can : CanAim p) :
    ∃ n ≤ 496, Realizes n (outside p o) := by
  obtain ⟨b⟩ := lowerPlan v.pic.lower v.down v.pic.good v.pic.points
  rcases d.sign.lt_or_eq with lt|eq
  case inr => exact ⟨419,by decide,d.oneAxis v.down eq⟩
  obtain ⟨_,f⟩ := flow d v lt b
  obtain ⟨_,k⟩ := f.view
  exact ⟨496,le_rfl,f.wrap (triCore k f.top f.mid f.low f.first (f.can can))⟩

lemma triEnd (d : Heading p o Ω) (v : Vista p o Ω) :
    ∃ n ≤ 496, Realizes n (outside p o) := by
  by_cases h : CanAim p
  · exact triOpen d v h
  obtain ⟨b⟩ := lowerPlan v.pic.lower v.down v.pic.good v.pic.points
  rcases lt_or_ge 0 b.f.k with s|s
  · rw [←v.pic.swapEnds_eq.2,←v.swap.pic.quarter_eq.2]
    exact triOpen (opposite v b s) v.swap.turn (swap_turn p h)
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
  exact triOpen dh v.turn.turn (.inr y)

end
end HexMesh.Cone.Collar.Window

