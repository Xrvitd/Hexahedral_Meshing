import Cone.TriBound
import Cone.SingleDial

namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


theorem measured_four {F : Planes} (a : Admissible q o) (m : Measured q o F)
    (d : Matched q F) : Realizes 476 (outside q o) := by
  have h := m.support
  have view : Vista q o (range q) := ⟨⟨a,fun i => mem_range_self i,fun i => ⟨_,h i⟩⟩,
    ⟨_,h 0,m.posU⟩,⟨_,h 6,m.posV⟩⟩
  apply triCore view _ _ _ _ m.aim
  · apply topSame
    exact cap_read (a.1 0) (a.1 1) (F 2) (F 0) (h 2).c0 (h 2).b0 (h 0).a0
      (h 0).b0 m.rear m.posU d.first
  · obtain ⟨r,s,t,u,v,w,z⟩ := meet_read (a.1 4) (a.1 5) (F 0) (F 6)
      (h 0).c0 (h 0).b0 (h 6).a0 (h 6).d0 m.posZ m.posV d.second
    exact ⟨r,⟨s,t,w⟩,⟨u,v,z⟩⟩
  · apply bottomSame
    exact cap_read (a.1 6) (a.1 7) (F 8) (F 6) (h 8).a0 (h 8).d0 (h 6).a0
      (h 6).b0 m.fore m.posV d.third
  · obtain ⟨g,u,w⟩ := m.sharp
    obtain ⟨s,t,e⟩ := read_ratio (a.1 2) (F 4) (h 4).c0 (h 4).b0 g
    obtain ⟨y,z,f⟩ := read_ratio (a.1 3) (F 1) (h 1).a0 (h 1).d0 u
    exact ⟨_,s,t,_,y,z,(div_lt_div_iff₀ g u).mpr w,e,f⟩

theorem oneTrident {F : Planes} (a : Admissible p o) (s : Layer p q o)
    (v : Measured q o F) (u : Matched q F) : Realizes 486 (outside p o) :=
  s.combine a (measured_four (s.inside a) v u)

theorem Dial.four (d : Dial) (a : Admissible p o) (s : Layer p q o)
    (r : d.Rails p q) (v : Measured q o d.output) : Realizes 486 (outside p o) :=
  oneTrident a s v (d.triple r)

end
end HexMesh.Cone.Collar.Window

namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem oneTrident_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    {q : Positions} {F : Window.Planes} (s : Layer p q o)
    (m : Window.Measured q o F) (u : Window.Matched q F) :
    ∃ t : Fin 486 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  exact quality_finish e k c h r (Window.oneTrident
    (original (embedded e) (View.of_convex k c h) (regular r)) s m u)

end
end HexMesh.Cone.Shell.Original
