import S488.Open
import S488.Coplanar
import BoundaryInput

/-! The theorem: 488 cells for every convex bicuboid, 482 if one end lies in one
plane with its neighbours. Hypotheses and conclusion are those of `paper496`. -/
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem star_up (h : Picture p o Ω) (t : TopOpen p o Ω) :
    ∃ k ≤ 488, Realizes k (outside p o) := by
  by_cases b : BottomOpen p o Ω
  · exact star_view ⟨h,t,b⟩
  obtain ⟨n,w,u⟩ := Crown.Setting.solve_star ⟨h,t,h.floor b⟩
  exact ⟨n,by omega,u⟩

theorem star_solve (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o) : ∃ n ≤ 488, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · exact star_up h top
  · rw [←h.swapEnds_eq.2]; exact star_up h.swapEnds_eq.1 bot

lemma top_volume (h : Picture p o Ω) (t : TopOpen p o Ω) :
    orient (p 3) (p 2) (p 0) (p 7) ≠ 0 := by
  obtain ⟨m,k,x⟩ := t
  have v : J (p 3) (p 2) (p 0) (p 7) = sense p o 0 := nearer k (h.good.2.1 0) x
  exact nzJ (by rw [v];exact h.good.2.1 0)

lemma low_volume (h : Picture p o Ω) (t : BottomOpen p o Ω) :
    orient (p 9) (p 8) (p 10) (p 5) ≠ 0 := by
  obtain ⟨m,k,x⟩ := t
  have v : J (p 9) (p 8) (p 10) (p 5) = sense p o 6 := nearer k (h.good.2.1 6) x
  exact nzJ (by rw [v];exact h.good.2.1 6)

lemma star_flat (h : Picture p o Ω) (t : TopOpen p o Ω)
    (z : orient (p 9) (p 8) (p 10) (p 5) = 0) : ∃ k ≤ 482, Realizes k (outside p o) :=
  Crown.Setting.solve_star ⟨h,t,h.floor (fun b => low_volume h b z)⟩

theorem flat_solve (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (ho : o ∈ interior Ω) (ad : Admissible p o)
    (z : orient (p 3) (p 2) (p 0) (p 7) = 0 ∨ orient (p 9) (p 8) (p 10) (p 5) = 0) :
    ∃ n ≤ 482, Realizes n (outside p o) := by
  have h := picture e k c ho ad
  rcases alternatives e k ho h.upper h.lower with top|bot
  · exact star_flat h top (z.resolve_left (top_volume h top))
  · rw [←h.swapEnds_eq.2]
    refine star_flat h.swapEnds_eq.1 bot ?_
    rw [show swapEnds p 9 = p 3 from rfl,show swapEnds p 8 = p 2 from rfl,
      show swapEnds p 10 = p 0 from rfl,show swapEnds p 5 = p 7 from rfl]
    exact z.resolve_right (low_volume h bot)
end
end HexMesh.Cone.Collar.Window

namespace HexMesh.Cone.Shell.Original.Boundary
open Set Collar
noncomputable section
variable {p : Positions} {Ω : Set Space}

theorem paper488 (k : IsCompact Ω) (cv : Convex ℝ Ω) (inside : (interior Ω).Nonempty)
    (skin : Covers p Ω) (contacts : Contacts p) (quads : Crosses p) :
    ∃ n ≤ 488, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, Trilinear.RegularQ1 (t i) ∧ Trilinear.HomeomorphicQ1 (t i)) := by
  obtain ⟨o,ho⟩ := inside
  obtain ⟨e,r⟩ := hypotheses k cv ho skin contacts quads
  obtain ⟨n,hn,proof⟩ := Window.star_solve (embedded e) k cv ho
    (original (embedded e) (View.of_convex k cv ho) (Original.regular r))
  exact ⟨n,hn,quality_finish e k cv ho r proof⟩

/-- `ABDX` or `KRJZ` has no volume: that end is coplanar with its four walls. -/
theorem paper482 (k : IsCompact Ω) (cv : Convex ℝ Ω) (inside : (interior Ω).Nonempty)
    (skin : Covers p Ω) (contacts : Contacts p) (quads : Crosses p)
    (flat : orient (p 3) (p 2) (p 0) (p 7) = 0 ∨ orient (p 9) (p 8) (p 10) (p 5) = 0) :
    ∃ n ≤ 482, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, Trilinear.RegularQ1 (t i) ∧ Trilinear.HomeomorphicQ1 (t i)) := by
  obtain ⟨o,ho⟩ := inside
  obtain ⟨e,r⟩ := hypotheses k cv ho skin contacts quads
  obtain ⟨n,hn,proof⟩ := Window.flat_solve (embedded e) k cv ho
    (original (embedded e) (View.of_convex k cv ho) (Original.regular r)) flat
  exact ⟨n,hn,quality_finish e k cv ho r proof⟩
end
end HexMesh.Cone.Shell.Original.Boundary
#print axioms HexMesh.Cone.Shell.Original.Boundary.paper488
#print axioms HexMesh.Cone.Shell.Original.Boundary.paper482
