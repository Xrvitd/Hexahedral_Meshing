import Cone.PortMesh
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}

theorem port_view (v : Vista p o Ω) : ∃ n ≤ 504, Realizes n (outside p o) := by
  rcases orient_top v.pic v.up with ⟨⟨d⟩⟩|⟨⟨d⟩⟩
  · exact either_end d v
  rw [←v.pic.quarter_eq.2]
  exact either_end d v.turn

theorem port_up (h : Picture p o Ω) (t : TopOpen p o Ω) :
    ∃ k ≤ 504, Realizes k (outside p o) := by
  by_cases b : BottomOpen p o Ω
  · exact port_view ⟨h,t,b⟩
  obtain ⟨n,w,u⟩ := Crown.Setting.solve ⟨h,t,h.floor b⟩
  exact ⟨n,by omega,u⟩

theorem port_solve (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o) : ∃ n ≤ 504, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · exact port_up h top
  · rw [←h.swapEnds_eq.2]; exact port_up h.swapEnds_eq.1 bot

end
end HexMesh.Cone.Collar.Window

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem port_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 504, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨n,hn,proof⟩ := Window.port_solve (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))
  exact ⟨n,hn,finish e k c h r proof⟩

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.port_intact
#print axioms HexMesh.Cone.Collar.Window.port_solve

