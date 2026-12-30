import Cone.TriGate

namespace HexMesh.Cone.Sweep.Trident
noncomputable section
open Collar Proj Filter Topology Params
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- A sweep in quotient coordinates. The transverse velocity may be
zero on a seam before the final, common regularization. -/
structure Trial (p : Frame4) (L R : H) (s : Rate) (c : Cut) (σ : ℤ) : Prop where
  frame : p.Pos
  dir : sgn p.det = σ
  speed : Nonneg s
  data : ∃ (x y : Rate) (d : ℝ), 0 < d ∧ At p L x d ∧ At p R y d ∧ OK x y s c d

def RimCheck (p : Frame4) (L R : H) :=
  ∃ (x y : Rate) (d : ℝ), 0 < d ∧ At p L x d ∧ At p R y d ∧ Across x y

variable {p q : Frame4} {s t x y : Rate} {k j : Cut} {L R : H} {d : ℝ} {σ : ℤ}
def hole (p : Frame4) (L : H) (s : Rate) (k : Cut) (w : Dye) (a b : ℝ) (z : Test) :=
  p.holes (p.move (up L p.o a) (excite p s b)) w k z

lemma Trial.fire (nz : σ ≠ 0) (h : Trial p L R s k σ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ b in tiny,
    Ready p (up L p.o a) (up R p.o a) (excite p s b) k σ := by
  obtain ⟨u,v,d,hd,x,y,z⟩ := h.data
  exact lift_ready hd h.speed z x y nz h.dir h.frame

lemma duo (w : Dye) (nz : σ ≠ 0) (left : Trial p L R s k σ) (right : Trial q R L t j (-σ))
    (a : p.a=q.a) (b : p.b=q.b) (o : p.o=q.o) {ρ : ℝ} (pos : 0 < ρ)
    (eq : R-L = ρ • (q.d-p.d)) (safe : RimCheck p L R) :
    ∀ᶠ h : ℝ in atTop, ∀ᶠ e in tiny,
    Realizes (k.cost+13+(j.cost+13)+6) (fun z => σ *
      ((p.disk w z - hole p L s k w h e z) - (q.disk w z - hole q R t j w h e z))) := by
  obtain ⟨x,y,d,hd,xl,yr,ac⟩ := safe
  filter_upwards [left.fire nz,right.fire (neg_ne_zero.mpr nz),lift_safe hd ac xl yr left.dir]
    with h u v f
  filter_upwards [u,v] with e l r
  rw [←o] at r
  have z : up R p.o h-up L p.o h = ρ • (q.d-p.d) := by
    unfold up;rw [add_sub_add_right_eq_sub,eq]
  apply (run w nz l r a b o pos z f).pointwise
  intro m
  unfold score hole
  rw [←o]

lemma solo (hp : p.Pos) (eq : sgn p.det = σ)
    (hd : 0 < d) (a : At p L x d) (b : At p R y d) (u : inside x uncut) (c : Across x y) :
    ∃ s, Trial p L R s uncut σ ∧ RimCheck p L R := by
  obtain ⟨s,v,h⟩ := free hd u c
  exact ⟨s,⟨hp,eq,v,x,y,d,hd,a,b,h⟩,x,y,d,hd,a,b,c⟩

lemma uncut_hole (p : Frame4) (L : H) (s : Rate) (w : Dye) (h e : ℝ) (z : Test) :
    hole p L s uncut w h e z = 0 := by
  simp [hole,Frame4.holes,uncut]

end
end HexMesh.Cone.Sweep.Trident

