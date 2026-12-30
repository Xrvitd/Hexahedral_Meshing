import Cone.Pull
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

variable {p : Positions} {o : Space} {Ω : Set Space}

lemma again (h : UpperPlan p o) {L : H} (z : Room h.f h.s o h.l L)
    (ad : Admissible p o) (lo : Lower p o Ω) (bot : BottomOpen p o Ω)
    (v : ∀ i, p i ∈ Ω) : Nonempty (LowerPlan (turnTop h L) o) := by
  let t := turnTop h L
  have inn : Admissible t o := (top_layer h z ad).inside ad
  have botde := (panels inn).2
  obtain ⟨l,l0,y⟩ := bot
  obtain ⟨m,m0⟩ := lo.side
  obtain ⟨r,r0⟩ := lo.other
  have ml : Support ∅ o (t 9) (t 8) (t 11) (t 10) (carried h.n L l) :=
    l0.move z.orig h.light.no h.light.nk h.light.nr h.light.ni h.light.nj (by simp)
  have aml : 0 < carried h.n L l (hom (t 5)) := by
    change 0 < carried _ _ _ (hom (stepAt h.n L (p 5)))
    rw [carried_step (z.orig.pos h.light.no) l (pushed z.orig.1 h.nz)]
    exact mul_pos (inv_pos.mpr (pushed z.orig.1 h.nz)) y
  have mm : Support (range t) o (t 8) (t 11) (t 7) (t 4) (carried h.n L m) :=
    m0.move z.orig h.light.no h.light.nr h.light.ni h.nx h.nw
      (lit_new h z m (fun u => m0.nonneg _ (v u)) (.inl m0.c0) (.inr m0.d0))
  have mr : Support (range t) o (t 10) (t 9) (t 5) (t 6) (carried h.n L r) :=
    r0.move z.orig h.light.no h.light.nj h.light.nk h.nz h.ny
      (lit_new h z r (fun u => r0.nonneg _ (v u)) (.inr r0.d0) (.inl r0.c0))
  obtain ⟨f,pf,lvl⟩ := normalize botde _ ml aml (inn.2.1 6)
  obtain ⟨s⟩ := f.exists_steps
  obtain ⟨n,hn⟩ := light pf s mm mr (mem_range_self _) (mem_range_self _)
    (mem_range_self _) (mem_range_self _) (mem_range_self _) (mem_range_self _) (panels inn).1.turn2
  exact ⟨⟨f,s,_,n,pf,lvl,ml.pos,hn⟩⟩

/-- Both end caps get a turn. The second homology preserves the ratio fixed
on the opposite cap by the first homology. -/
theorem twin (ad : Admissible p o) (a : Upper p o Ω) (b : Lower p o Ω)
    (v : ∀ i, p i ∈ Ω) (top : TopOpen p o Ω) (bot : BottomOpen p o Ω) :
    Realizes 637 (outside p o) := by
  obtain ⟨h⟩ := upperPlan a top ad v
  obtain ⟨L,z⟩ := h.enough
  have layer := top_layer h z ad
  have inn := layer.inside ad
  obtain ⟨g⟩ := again h z ad b bot v
  obtain ⟨K,t⟩ := g.enough
  have layer₂ := bottom_layer g t inn
  have hit₁ : Same (turnBottom g K) 0 1 := topSame (g.preserves t (h.tune z))
  have hit₂ : Same (turnBottom g K) 6 7 := bottomSame (g.tune t)
  exact layer.combine ad (layer₂.combine inn
    (project (layer₂.inside inn) ⟨true,false,false,true,false⟩
      ⟨fun _ => hit₁,by simp,by simp,fun _ => hit₂,by simp⟩))

lemma open_of_volume {a b c d x : Space} {l : FormH}
    (nz : J a b d o ≠ 0) (s : Support Ω o a b c d l) (hx : x ∈ Ω) (h : orient a b d x ≠ 0) :
    0 < l (hom x) := by
  have g := height (nzJ nz) l s.a0 s.b0 s.d0 s.pos.ne' (hom x)
  apply lt_of_le_of_ne (s.nonneg _ hx)
  intro eq
  rw [←eq,zero_mul] at g
  exact (mul_ne_zero s.pos.ne' h) g

def Both (p : Positions) : Prop :=
  orient (p 3) (p 2) (p 0) (p 7) ≠ 0 ∧ orient (p 9) (p 8) (p 10) (p 5) ≠ 0

theorem double (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) (yes : Both p) : Realizes 637 (outside p o) := by
  obtain ⟨a,b⟩ := skins e k c ho ad
  obtain ⟨l,h⟩ := a.cap
  obtain ⟨m,r⟩ := b.cap
  have v := all_vertices e k
  exact twin ad a b v ⟨l,h,open_of_volume (ad.2.1 0) h (v 7) yes.1⟩
      ⟨m,r,open_of_volume (ad.2.1 6) r (v 5) yes.2⟩
end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem double_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) :
    ∃ t : Fin 637 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) :=
  finish e k c h r (double (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r)) b)
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.double_intact
