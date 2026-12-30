import Cone.PlainPairs
import Cone.CrownRatio

/-!
All five pairs are filled separately after matching the triangular grids.
No numerical test for a fortunate extra agreement is required.
-/
namespace HexMesh.Cone.Collar.PlainFill
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p : Positions} {o : Space} {Ω : Set Space}

/-- A uniform proof with one shell. -/
theorem single (d : Heading p o Ω) : Realizes 651 (outside p o) := by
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
  exact layer.combine ad (Plain.project (layer.inside ad) ⟨true,false,true,false,false⟩
    ⟨fun _ => top,by simp,fun _ => mid,by simp,by simp⟩)

theorem uniform (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) : Realizes 651 (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · obtain ⟨_,eq,⟨d⟩,_⟩ := choose_top h top
    rw [←eq]; exact single d
  · obtain ⟨a,b⟩ := h.swapEnds_eq
    obtain ⟨_,eq,⟨d⟩,_⟩ := choose_top a bot
    rw [←b,←eq]; exact single d

/-- With two open ends, use two shells. Three pairs qualify directly. -/
theorem double (d : Heading p o Ω) (bot : BottomOpen p o Ω) :
    Realizes 544 (outside p o) := by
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
    (Plain.project (layer₂.inside inn) ⟨true,false,true,true,false⟩
      ⟨fun _ => top,by simp,fun _ => mid,fun _ => lower,by simp⟩))

/-- The flat-end cap consists of six cells. The remaining five pairs again
    use exactly three direct projections and two full inserts. -/
theorem flat (s : Crown.Setting p o Ω) : Realizes 530 (outside p o) := by
  obtain ⟨_,t⟩ := s.dial
  obtain ⟨x,u⟩ := t.inside s
  have a := Plain.project (u.admissible s t).1 ⟨true,true,true,false,false⟩
    ⟨fun _ => t.top,fun _ => t.axis,fun _ => t.middle,by simp,by simp⟩
  apply ((u.six s t).add a).pointwise
  intro z
  ring

theorem up (h : Picture p o Ω) (t : TopOpen p o Ω) :
    Realizes 544 (outside p o) ∨ Realizes 530 (outside p o) := by
  by_cases b : BottomOpen p o Ω
  · obtain ⟨_,eq,⟨d⟩,w⟩ := choose_top h t
    rw [←eq]; exact .inl (double d (w b))
  exact .inr (flat ⟨h,t,h.floor b⟩)

theorem solve (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o) :
    Realizes 544 (outside p o) ∨ Realizes 530 (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · exact up h top
  · rw [←h.swapEnds_eq.2]; exact up h.swapEnds_eq.1 bot
end
end HexMesh.Cone.Collar.PlainFill

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem plain651_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ t : Fin 651 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  exact finish e k c h r (PlainFill.uniform (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)))

theorem plain544_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 544, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  rcases PlainFill.solve (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)) with a|a
  · exact ⟨544,by decide,finish e k c h r a⟩
  · exact ⟨530,by decide,finish e k c h r a⟩
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Collar.PlainFill.single
#print axioms HexMesh.Cone.Collar.PlainFill.double
#print axioms HexMesh.Cone.Collar.PlainFill.flat
#print axioms HexMesh.Cone.Shell.Original.plain651_intact
#print axioms HexMesh.Cone.Shell.Original.plain544_intact
