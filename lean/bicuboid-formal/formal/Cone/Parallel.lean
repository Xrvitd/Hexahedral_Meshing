import Cone.Strut
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.five (d : Heading p o Ω) (bot : BottomOpen p o Ω)
    (up : Same p 2 3) (low : Same p 8 9) :
    Realizes 310 (outside p o) := by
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
  have axis := h.longitudinal z (top_zero d.matchP ad up)
  have sec := axis.map (push u.n K) (pushed r.orig.1 u.ny) (pushed r.orig.1 u.light.nj)
    (pushed r.orig.1 u.light.ni) (pushed r.orig.1 u.nx)
    (pushed r.orig.1 u.light.nk) (pushed r.orig.1 u.nz)
  have pair₁ : Same (turnBottom u K) 2 3 := by
    obtain ⟨w,s,t,i,j,q₁,q₂⟩ := sec
    exact ⟨w,⟨s,t,q₁⟩,⟨i,j,q₂⟩⟩
  have z₀ : u.f.k = 0 := by rw [eq];change b.f.k = 0;exact bottom_zero b.matched ad low
  have pair₄ := lower_axis u r z₀
  exact layer.combine ad (layer₂.combine inn
    (project (layer₂.inside inn) ⟨true,true,true,true,true⟩
      ⟨fun _ => top,fun _ => pair₁,fun _ => mid,fun _ => lower,fun _ => pair₄⟩))

theorem parallelCaps (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o) (b : Both p)
    (up : Same p 2 3) (low : Same p 8 9) : Realizes 310 (outside p o) := by
  have h := picture e k c ho ad
  obtain ⟨l,s⟩ := h.upper.cap
  obtain ⟨m,r⟩ := h.lower.cap
  have hx := open_of_volume (ad.2.1 0) s (h.points 7) b.1
  obtain ⟨f,pf,lv⟩ := normalize h.upper.toDeck _ s hx (ad.2.1 0)
  have d : Heading p o Ω := ⟨h,f,(top_zero pf ad up).le,l,lv,s.pos,pf⟩
  exact d.five ⟨m,r,open_of_volume (ad.2.1 6) r (h.points 5) b.2⟩ up low
end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar Adaptive
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

/-- The two longitudinal tests are on the input coordinates. -/
theorem ruled_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p)
    (up : Same p 2 3) (low : Same p 8 9) :
    ∃ t : Fin 310 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) :=
  finish e k c h r (parallelCaps (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)) b up low)
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.ruled_intact
