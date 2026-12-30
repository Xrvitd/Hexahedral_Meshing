import Cone.Dispatch

namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2100000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}

def Advance (p : Positions) := Ahead (p 4) (p 0) (p 1) (p 5) (p 3) (p 7)
lemma advance_lt {q : Face → Shape} (e : Advance p) (h : Ordered p o q) :
    (q 2).b < (q 3).b := by
  obtain ⟨r,s,t,v,w,z,a,l,u⟩ := e
  rw [← (checked h 2 r).mp ⟨s,t,l⟩,← (checked h 3 v).mp ⟨w,z,u⟩]
  exact a

lemma improve (ad : Admissible p o) (top : Same p 0 1) (mid : Same p 4 5)
    (ok : Advance p) : Realizes 609 (outside p o) := by
  obtain ⟨q,h⟩ := ad.order
  exact dispatch ad h ⟨true,false,true,false,false⟩
    ⟨fun _ => top,by simp,fun _ => mid,by simp,by simp⟩ ⟨false,true,false,false,false⟩
    ⟨(by intro e; cases e),fun _ => advance_lt ok h,(by intro e; cases e),(by intro e; cases e),(by intro e; cases e)⟩

lemma improve₂ (ad : Admissible p o) (top : Same p 0 1) (mid : Same p 4 5) (lower : Same p 6 7)
    (ok : Advance p) : Realizes 500 (outside p o) := by
  obtain ⟨q,h⟩ := ad.order
  exact dispatch ad h ⟨true,false,true,true,false⟩
    ⟨fun _ => top,by simp,fun _ => mid,fun _ => lower,by simp⟩ ⟨false,true,false,false,false⟩
    ⟨(by intro e; cases e),fun _ => advance_lt ok h,(by intro e; cases e),(by intro e; cases e),(by intro e; cases e)⟩

lemma Heading.focus (d : Heading p o Ω) : ∃ n ≤ 619, Realizes n (outside p o) := by
  rcases d.sign.lt_or_eq with lt|eq
  case inr => exact ⟨518,by decide,d.spoke eq⟩
  have ad := d.frame.good
  have far : D (p 6) (p 5) (p 9) (p 10) := ad.1 5
  obtain ⟨α,β,γ,δ,ha,hb,_,_,eq⟩ := far
  obtain ⟨h,ok⟩ := d.setup (div_pos ha d.matchP.y'.1) (div_pos hb d.matchP.z'.1)
  obtain ⟨L,z⟩ := h.enough
  have top : Same (h.move L) 0 1 := topSame (h.tune z)
  have mid : Same (h.move L) 4 5 := by
    apply h.extra (γ:=γ) (δ:=δ) z (div_pos ha d.matchP.y'.1) ok
    have q {X : H} {x : Space} (p : Rep X x) (t : ℝ) :
        (t/X 3) • X = t • hom x := by
      calc
        _ = (t/X 3) • (X 3 • hom x) := congrArg (fun a => (t/X 3) • a) p.eq
        _ = _ := by rw [smul_smul,div_mul_cancel₀ _ p.1.ne']
    rw [q d.matchP.y',q d.matchP.z']
    exact eq
  have layer := h.layer z ad
  exact ⟨619,by decide,layer.combine ad (improve (layer.inside ad) top mid (h.ahead z lt))⟩

lemma Heading.focus₂ (d : Heading p o Ω) (bot : BottomOpen p o Ω) :
    ∃ n ≤ 520, Realizes n (outside p o) := by
  rcases d.sign.lt_or_eq with lt|eq
  case inr => exact ⟨419,by decide,d.oneAxis bot eq⟩
  have ad := d.frame.good
  obtain ⟨b⟩ := lowerPlan d.frame.lower bot ad d.frame.points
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
  exact ⟨520,by decide,layer.combine ad (layer₂.combine inn
    (improve₂ (layer₂.inside inn) top mid lower sec))⟩

theorem focused (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) : ∃ n ≤ 619, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top h top
    rw [←eq]; exact d.focus
  · obtain ⟨a,b⟩ := h.swapEnds_eq
    obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top a bot
    rw [←b,←eq]; exact d.focus

theorem focused₂ (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) (b : Both p) : ∃ n ≤ 520, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  obtain ⟨l,s⟩ := h.upper.cap
  obtain ⟨m,r⟩ := h.lower.cap
  obtain ⟨t,eq,⟨d⟩,keep⟩ := choose_top h
    ⟨l,s,open_of_volume (ad.2.1 0) s (h.points 7) b.1⟩
  rw [←eq]
  exact d.focus₂ (keep ⟨m,r,open_of_volume (ad.2.1 6) r (h.points 5) b.2⟩)
end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem focused_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 619, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨n,hn,proof⟩ := focused (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))
  exact ⟨n,hn,finish e k c h r proof⟩

theorem focused₂_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) :
    ∃ n ≤ 520, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨n,hn,proof⟩ := focused₂ (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)) b
  exact ⟨n,hn,finish e k c h r proof⟩

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.focused_intact
#print axioms HexMesh.Cone.Shell.Original.focused₂_intact

