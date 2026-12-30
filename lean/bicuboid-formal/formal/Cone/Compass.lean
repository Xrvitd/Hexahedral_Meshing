import Cone.FaceChoice
/-! Turn the cap and synchronize a waist edge in a single ten-cell layer.
A cyclic relabelling makes the offset constraints one-sided. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.single (d : Heading p o Ω) : Realizes 627 (outside p o) := by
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
  exact layer.combine ad (project (layer.inside ad) ⟨true,false,true,false,false⟩
    ⟨fun _ => top,by simp,fun _ => mid,by simp,by simp⟩)

theorem compass (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) : Realizes 627 (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top h top
    rw [←eq]; exact d.single
  · obtain ⟨a,b⟩ := h.swapEnds_eq
    obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top a bot
    rw [←b,←eq]; exact d.single
end
end HexMesh.Cone.Collar
namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem compass_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ t : Fin 627 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) :=
  finish e k c h r (compass (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)))
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.compass_intact
