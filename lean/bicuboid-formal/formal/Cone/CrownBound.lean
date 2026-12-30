import Cone.CrownRatio
namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}

lemma Setting.flip (s : Setting p o Ω) : Setting (mirror p) o Ω := by
  obtain ⟨l,r,t⟩ := s.top
  have w : 0 < l (hom (p 6)) := outer_positive s.picture r t 1
  exact ⟨s.picture.mirror_eq.1,⟨l,⟨r.pos,r.b0,r.a0,r.d0,r.c0,r.nonneg⟩,w⟩,s.low.mirror⟩

theorem Setting.solve (s : Setting p o Ω) : ∃ k ≤ 490, Realizes k (outside p o) := by
  obtain ⟨_,t⟩ := s.dial
  rcases rotate_rising s.picture.good with a|b|c
  · exact t.fill s (.inl a)
  · exact t.fill s (.inr b)
  · obtain ⟨_,v⟩ := s.flip.dial
    rw [←s.picture.mirror_eq.2]
    exact v.fill s.flip (.inl c)

theorem up (h : Picture p o Ω) (t : TopOpen p o Ω) :
    ∃ k ≤ 520, Realizes k (outside p o) := by
  by_cases b : BottomOpen p o Ω
  · obtain ⟨_,eq,⟨d⟩,w⟩ := choose_top h t
    rw [←eq]
    exact d.focus₂ (w b)
  obtain ⟨n,w,u⟩ := Setting.solve ⟨h,t,h.floor b⟩
  exact ⟨n,by omega,u⟩

theorem solve (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o) : ∃ n ≤ 520, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · exact up h top
  · rw [←h.swapEnds_eq.2]; exact up h.swapEnds_eq.1 bot

theorem flat (h : Picture p o Ω) (z : OpenFlat p) :
    ∃ k ≤ 490, Realizes k (outside p o) := by
  obtain ⟨l,r⟩ := h.upper.cap
  have t : TopOpen p o Ω := ⟨l,r,open_of_volume (h.good.2.1 0) r (h.points 7) z.1⟩
  have b : ¬BottomOpen p o Ω := by
    rintro ⟨m,k,x⟩
    have v : J (p 9) (p 8) (p 10) (p 5) = sense p o 6 := nearer k (h.good.2.1 6) x
    apply h.good.2.1 6
    rw [←v,J,z.2,sgn_zero]
  exact Setting.solve ⟨h,t,h.floor b⟩
end
end HexMesh.Cone.Collar.Crown

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem crown_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 520, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨n,hn,proof⟩ := Crown.solve (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))
  exact ⟨n,hn,finish e k c h r proof⟩

theorem crown_flat_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (z : Redraw.OpenFlat p ∨ Redraw.OpenFlat (swapEnds p)) :
    ∃ n ≤ 490, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have b := picture (embedded e) k c h (original (embedded e) (View.of_convex k c h) (regular r))
  have w : ∃ n ≤ 490, Realizes n (outside p o) := by
    rcases z with a|a
    · exact Crown.flat b a
    · rw [←b.swapEnds_eq.2]; exact Crown.flat b.swapEnds_eq.1 a
  obtain ⟨n,hn,proof⟩ := w
  exact ⟨n,hn,finish e k c h r proof⟩
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.crown_intact
#print axioms HexMesh.Cone.Shell.Original.crown_flat_intact
