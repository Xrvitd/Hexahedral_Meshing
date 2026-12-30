import Cone.United
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2400000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.joined (d : Heading p o Ω) (low : Floor p o) :
    ∃ u, ∃ h : Motor p u d.f, Admissible p u ∧ outside p u = outside p o ∧
      ∃ L, Vault d.f h.g u h.l L ∧ OpenRay (h.move L) u ∧
        Same (h.move L) 0 1 ∧ Same (h.move L) 4 5 := by
  have ad := d.frame.good
  have far : D (p 6) (p 5) (p 9) (p 10) := ad.1 5
  obtain ⟨α,β,γ,δ,ha,hb,_,_,eq⟩ := far
  obtain ⟨b,ok⟩ := d.setup (div_pos ha d.matchP.y'.1) (div_pos hb d.matchP.z'.1)
  obtain ⟨u,h,sg,au,eqo,L,z,g⟩ := b.open_center low d.frame
  rw [←sg] at ok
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
  exact ⟨u,h,au,eqo,L,z,g,top,mid⟩

lemma Heading.glue_axis (d : Heading p o Ω) (low : Floor p o) (eq : d.f.k = 0)
    (r : Rising p ∨ Same p 6 7) : ∃ n ≤ 494, Realizes n (outside p o) := by
  obtain ⟨u,h,ad,eqo,L,z,g,top,mid⟩ := d.joined low
  have layer := h.layer z ad
  have axis := (long₁ _).mpr (h.longitudinal z eq)
  obtain ⟨n,s,t⟩ := thread_cases (layer.inside ad) top mid g axis
    (r.imp (h.rising z) (h.tie z))
  rw [←eqo]
  exact ⟨10+n,by omega,layer.combine ad t⟩

lemma Heading.glue (d : Heading p o Ω) (low : Floor p o) (r : Rising p ∨ Same p 6 7) :
    ∃ n ≤ 595, Realizes n (outside p o) := by
  rcases d.sign.lt_or_eq with lt|eq
  case inr =>
    obtain ⟨n,s,t⟩ := d.glue_axis low eq r
    exact ⟨n,by omega,t⟩
  obtain ⟨u,h,ad,eqo,L,z,g,top,mid⟩ := d.joined low
  have layer := h.layer z ad
  obtain ⟨n,s,t⟩ := unite_cases (layer.inside ad) top mid g (h.ahead z lt)
    (r.imp (h.rising z) (h.tie z))
  rw [←eqo]
  exact ⟨10+n,by omega,layer.combine ad t⟩

lemma Heading.glue_first (d : Heading p o Ω) (z : d.f.k = 0) :
    ∃ n ≤ 494, Realizes n (outside p o) := by
  by_cases bot : BottomOpen p o Ω
  · obtain ⟨n,s,t⟩ := d.finishFirst z bot
    exact ⟨n,by omega,t⟩
  have low := d.frame.floor bot
  rcases rotate_rising d.frame.good with first|tie|last
  · exact d.glue_axis low z (.inl first)
  · exact d.glue_axis low z (.inr tie)
  · rw [←d.frame.mirror_eq.2]
    exact d.mirror.glue_axis low.mirror z (.inl last)

lemma Heading.shared (d : Heading p o Ω) : ∃ n ≤ 595, Realizes n (outside p o) := by
  by_cases bot : BottomOpen p o Ω
  · obtain ⟨n,s,t⟩ := d.focus₂ bot
    exact ⟨n,by omega,t⟩
  have low := d.frame.floor bot
  rcases rotate_rising d.frame.good with first|tie|last
  · exact d.glue low (.inl first)
  · exact d.glue low (.inr tie)
  · rw [←d.frame.mirror_eq.2]
    exact d.mirror.glue low.mirror (.inl last)

theorem shared (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) : ∃ n ≤ 595, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top h top
    rw [←eq]; exact d.shared
  · obtain ⟨a,b⟩ := h.swapEnds_eq
    obtain ⟨t,eq,⟨d⟩,_⟩ := choose_top a bot
    rw [←b,←eq]; exact d.shared

end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem shared_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 595, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨n,hn,proof⟩ := shared (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))
  exact ⟨n,hn,finish e k c h r proof⟩


theorem glue_first_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (a : UpAxis p ∨ DownAxis p) :
    ∃ n ≤ 494, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have w := picture (embedded e) k c h (original (embedded e) (View.of_convex k c h) (regular r))
  obtain ⟨t,eq,d,z,bot⟩ := w.axis a

  obtain ⟨n,hn,y⟩ := d.glue_first z
  rw [eq] at y
  exact ⟨n,hn,finish e k c h r y⟩

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.glue_first_intact

#print axioms HexMesh.Cone.Shell.Original.shared_intact
