import Cone.BarFlow
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


lemma lower_dir (v : Vista p o Ω) (d : Heading p o Ω) (b : LowBars p) :
    Realizes 302 (outside p o) ∨ (¬ Bars p ∧ Realizes 403 (outside p o)) := by
  obtain ⟨t,e,v',⟨d'⟩,y,g,w⟩ := shift_bars v d b
  obtain ⟨u⟩ := lowerPlan v'.pic.lower v'.down v'.pic.good v'.pic.points
  have z := bottom_zero u.matched v'.pic.good g.agree
  rw [←e]
  rcases d'.sign.lt_or_eq with l|l
  · exact .inr ⟨fun h => l.ne (top_zero d'.matchP v'.pic.good (w h).agree),bar_neg v' d' u l z y⟩
  exact .inl (bar_zero v' d' u l z y)

lemma lower (v : Vista p o Ω) (b : LowBars p) :
    Realizes 302 (outside p o) ∨ (¬ Bars p ∧ Realizes 403 (outside p o)) := by
  rcases orient_top v.pic v.up with ⟨⟨d⟩⟩|⟨⟨d⟩⟩
  · exact lower_dir v d b
  rw [←v.pic.quarter_eq.2]
  exact (lower_dir v.turn d b.turn).imp_right
    (fun e => ⟨fun k => e.1 k.turn,e.2⟩)

lemma one (v : Vista p o Ω) (b : Same p 2 3 ∨ Same p 8 9) :
    ∃ n ≤ 403, Realizes n (outside p o) := by
  have l {p : Positions} (v : Vista p o Ω) (b : LowBars p) :
      ∃ n ≤ 403, Realizes n (outside p o) := by
    rcases lower v b with a|a
    · exact ⟨302,by decide,a⟩
    exact ⟨403,le_rfl,a.2⟩
  rcases b with b|b
  · rw [←v.pic.swapEnds_eq.2]
    apply l v.swap
    rw [←bars_iff,twice]
    exact bars v b
  exact l v (low_bars v b)

lemma of_both (v : Picture p o Ω) (b : Both p) : Vista p o Ω := by
  obtain ⟨l,s⟩ := v.upper.cap
  obtain ⟨m,r⟩ := v.lower.cap
  exact ⟨v,⟨l,s,open_of_volume (v.good.2.1 0) s (v.points 7) b.1⟩,
    ⟨m,r,open_of_volume (v.good.2.1 6) r (v.points 5) b.2⟩⟩
end
end HexMesh.Cone.Collar.Window

namespace HexMesh.Cone.Shell.Original
open Set Collar Adaptive
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem bar_one_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) (a : Same p 2 3 ∨ Same p 8 9) :
    ∃ n ≤ 403, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have v := Window.of_both (picture (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))) b
  obtain ⟨n,hn,t⟩ := Window.one v a
  exact ⟨n,hn,finish e k c h r t⟩

theorem bar_two_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) (a : Same p 2 3) (z : Same p 8 9) :
    ∃ t : Fin 302 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i x, t i x ∈ frontier Ω → t i x ∈ range p) := by
  have v := Window.of_both (picture (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))) b
  have t := (Window.lower v (Window.low_bars v z)).resolve_right (fun u => u.1 (Window.bars v a))
  exact finish e k c h r t
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.bar_one_intact
#print axioms HexMesh.Cone.Shell.Original.bar_two_intact
