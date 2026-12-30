import Cone.ChainMesh
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2400000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.reversed (d : Heading p o Ω) (r : Rising p ∨ Same p 6 7) :
    ∃ n ≤ 603, Realizes n (outside p o) := by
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

  obtain ⟨n,s,t⟩ := chain_cases (layer.inside ad) top mid (h.ahead z lt)
    (r.imp (h.rising z) (h.tie z))
  exact ⟨10+n,by omega,layer.combine ad t⟩

lemma Heading.directed (d : Heading p o Ω) : ∃ n ≤ 603, Realizes n (outside p o) := by
  rcases rotate_rising d.frame.good with first|tie|last
  · exact d.reversed (.inl first)
  · exact d.reversed (.inr tie)
  · rw [←d.frame.mirror_eq.2]
    exact d.mirror.reversed (.inl last)

theorem directed (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) : ∃ n ≤ 603, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top h top
    rw [←eq]; exact d.directed
  · obtain ⟨a,b⟩ := h.swapEnds_eq
    obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top a bot
    rw [←b,←eq]; exact d.directed

end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem directed_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 603, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨n,hn,proof⟩ := directed (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))
  exact ⟨n,hn,finish e k c h r proof⟩

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.directed_intact

