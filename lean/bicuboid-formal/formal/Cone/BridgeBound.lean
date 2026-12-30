import Cone.BridgeWindow
namespace HexMesh.Cone.Shell.Original
open Set Collar Trilinear Sweep.Net
noncomputable section
variable {p q : Positions} {o : Space} {Ω : Set Space}

private lemma tail_ad {d : ℕ} (path : Stack o d p q)
    (a : Admissible p o) : Admissible q o := by
  induction path with
  | base => exact a
  | next first _ ih => exact ih (first.inside a)

theorem bridgeWindow_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    {d : ℕ} (path : Stack o d p q) (t : Fold.JoinData q o)
    {s : ℝ} (ok : t.Window s) :
    ∃ t : Fin (10*d+450) → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  have a := original (embedded e) (View.of_convex k c h) (regular r)
  obtain ⟨g⟩ := t.build ok (tail_ad path a)
  exact fold_intact e k c h r path g

theorem bridgeWindow_base_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (t : Fold.JoinData p o)
    {s : ℝ} (ok : t.Window s) :
    ∃ t : Fin 450 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  exact bridgeWindow_intact e k c h r (.base p) t ok

theorem bridgeWindow_one_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (path : Layer p q o) (t : Fold.JoinData q o)
    {s : ℝ} (ok : t.Window s) :
    ∃ t : Fin 460 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  exact bridgeWindow_intact e k c h r (.next path (.base q)) t ok

theorem bridgeWindow_two_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i)
    (path : Stack o 2 p q) (t : Fold.JoinData q o)
    {s : ℝ} (ok : t.Window s) :
    ∃ t : Fin 470 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j z, wallQuad (t j) z = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) ∧
      (∀ i, RegularQ1 (t i) ∧ HomeomorphicQ1 (t i)) := by
  exact bridgeWindow_intact e k c h r path t ok

end
end HexMesh.Cone.Shell.Original


#print axioms HexMesh.Cone.Shell.Original.bridgeWindow_two_intact
