import Cone.Twin

/-! Glue any certified sequence of ten-cell layers to the adaptive projection.
This also covers accidental extra agreements on a turned shell. -/
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive

noncomputable section
inductive Stack (o : Space) : ℕ → Positions → Positions → Prop
  | base (p : Positions) : Stack o 0 p p
  | next {n : ℕ} {p t u : Positions} :
      Layer p t o → Stack o n t u → Stack o (n+1) p u

theorem Stack.use {n : ℕ} {o : Space} {p t : Positions}
    (path : Stack o n p t) (ad : Admissible p o) (m : Mask) (ok : m.Allowed t) :
    Realizes (10*n + m.size) (outside p o) := by
  induction path with
  | base => simpa only [Nat.mul_zero, zero_add] using project ad m ok
  | @next j p t u h _ ih =>
    rw [show 10*(j+1)+m.size = 10 + (10*j+m.size) by omega]
    exact h.combine ad (ih (h.inside ad) ok)

end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar Adaptive
noncomputable section
variable {p t : Positions} {o : Space} {Ω : Set Space} {n : ℕ}

theorem stack_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (path : Stack o n p t) :
    ∃ v : Fin (10*n + (835 - 109*(choice t).count)) → Corner → Space, Mesh v Ω ∧
      (∀ i, ∃ j s, wallQuad (v j) s = surface p i) ∧
      (∀ i z, v i z ∈ frontier Ω → v i z ∈ range p) := by
  have eq := cost (choice t)
  rw [show 835 - 109 * (choice t).count = (choice t).size by omega]
  exact finish e k c h r
    (path.use (original (embedded e) (View.of_convex k c h) (regular r)) _ (accepted t))
end
end HexMesh.Cone.Shell.Original
