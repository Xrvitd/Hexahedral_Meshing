import Cone.Slide
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 1950000
set_option maxRecDepth 3500
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.slopes (d : Heading p o Ω) (z₀ : d.f.k = 0) (r : Rising p ∨ Same p 6 7) :
    ∃ n ≤ 502, Realizes n (outside p o) := by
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
  have axis := (long₁ _).mpr (h.longitudinal z z₀)

  obtain ⟨n,s,t⟩ := slide_cases (layer.inside ad) top mid axis
    (r.imp (h.rising z) (h.tie z))
  exact ⟨10+n,by omega,layer.combine ad t⟩

lemma Heading.slide (d : Heading p o Ω) (z : d.f.k = 0) :
    ∃ n ≤ 502, Realizes n (outside p o) := by
  rcases rotate_rising d.frame.good with first|tie|last
  · exact d.slopes z (.inl first)
  · exact d.slopes z (.inr tie)
  · rw [←d.frame.mirror_eq.2]
    exact d.mirror.slopes z (.inl last)

end
end HexMesh.Cone.Collar
namespace HexMesh.Cone.Shell.Original
open Set Collar Adaptive
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem slide_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (a : UpAxis p ∨ DownAxis p) :
    ∃ n ≤ 502, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have w := picture (embedded e) k c h (original (embedded e) (View.of_convex k c h) (regular r))
  obtain ⟨t,eq,d,z,bot⟩ := w.axis a

  obtain ⟨n,hn,y⟩ := d.slide z
  rw [eq] at y
  exact ⟨n,hn,finish e k c h r y⟩

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.slide_intact
