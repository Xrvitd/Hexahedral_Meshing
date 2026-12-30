import Cone.CornerFlow
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma Vista.turn (a : Vista p o Ω) : Vista (quarter p) o Ω := by
  obtain ⟨l,r,t⟩ := a.up
  obtain ⟨m,s,u⟩ := a.down
  exact ⟨a.pic.quarter_eq.1,
    ⟨l,⟨r.pos,r.b0,r.c0,r.d0,r.a0,r.nonneg⟩,Diag.pos a.pic.upper.xy l r.a0 r.b0 t⟩,
    ⟨m,⟨s.pos,s.b0,s.c0,s.d0,s.a0,s.nonneg⟩,Diag.pos a.pic.lower.xy m s.a0 s.b0 u⟩⟩

def opposite (a : Vista p o Ω) (b : LowerPlan p o) (t : 0 < b.f.k) :
    Heading (quarter (swapEnds p)) o Ω := by
  obtain ⟨c,y,_,_⟩ := levels b.level
  have q := b.matched
  exact ⟨a.swap.turn.pic,b.f.turn,neg_nonpos.mpr t.le,b.l,
    ⟨b.level.b0,c,b.level.a0,y⟩,b.high,
    ⟨q.b',q.c',q.d',q.a',q.y',q.z',q.w',q.x'⟩⟩

lemma finish_view (d : Heading p o Ω) (v : Vista p o Ω) :
    ∃ n ≤ 512, Realizes n (outside p o) := by
  obtain ⟨b⟩ := lowerPlan v.pic.lower v.down v.pic.good v.pic.points
  by_cases r : CanAim p
  · exact by_flow d v b (.inl r)
  rcases lt_or_ge 0 b.f.k with h|h
  · have z := v.swap.turn
    obtain ⟨c⟩ := lowerPlan z.pic.lower z.down z.pic.good z.pic.points
    rw [←v.pic.swapEnds_eq.2,←v.swap.pic.quarter_eq.2]
    exact by_flow (opposite v b h) z c (.inl (swap_turn p r))
  exact by_flow d v b (.inr h)

theorem view (v : Vista p o Ω) : ∃ n ≤ 512, Realizes n (outside p o) := by
  rcases orient_top v.pic v.up with ⟨⟨d⟩⟩|⟨⟨d⟩⟩
  · exact finish_view d v
  rw [←v.pic.quarter_eq.2]
  exact finish_view d v.turn

theorem up (h : Picture p o Ω) (t : TopOpen p o Ω) :
    ∃ k ≤ 512, Realizes k (outside p o) := by
  by_cases b : BottomOpen p o Ω
  · exact view ⟨h,t,b⟩
  obtain ⟨n,w,u⟩ := Crown.Setting.solve ⟨h,t,h.floor b⟩
  exact ⟨n,by omega,u⟩

theorem solve (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o) : ∃ n ≤ 512, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · exact up h top
  · rw [←h.swapEnds_eq.2]; exact up h.swapEnds_eq.1 bot

end
end HexMesh.Cone.Collar.Window

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem window_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) :
    ∃ n ≤ 512, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  obtain ⟨n,hn,proof⟩ := Window.solve (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))
  exact ⟨n,hn,finish e k c h r proof⟩

end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.window_intact
#print axioms HexMesh.Cone.Collar.Window.by_both
