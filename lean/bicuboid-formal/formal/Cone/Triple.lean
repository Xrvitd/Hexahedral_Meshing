import Cone.Sync
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.dual (d : Heading p o Ω) (bot : BottomOpen p o Ω) :
    Realizes 528 (outside p o) := by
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
  exact layer.combine ad (layer₂.combine inn
    (project (layer₂.inside inn) ⟨true,false,true,true,false⟩
      ⟨fun _ => top,by simp,fun _ => mid,fun _ => lower,by simp⟩))

theorem triple (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) (b : Both p) : Realizes 528 (outside p o) := by
  have h := picture e k c ho ad
  obtain ⟨l,s⟩ := h.upper.cap
  obtain ⟨m,r⟩ := h.lower.cap
  obtain ⟨t,eq,⟨d⟩,keep⟩ := choose_top h
    ⟨l,s,open_of_volume (ad.2.1 0) s (h.points 7) b.1⟩
  rw [←eq]
  exact d.dual (keep ⟨m,r,open_of_volume (ad.2.1 6) r (h.points 5) b.2⟩)
end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem triple_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) :
    ∃ t : Fin 528 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) :=
  finish e k c h r (triple (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)) b)
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.triple_intact
