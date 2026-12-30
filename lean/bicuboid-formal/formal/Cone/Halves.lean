import Cone.Plate
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
variable {p : Positions} {o a b c d x : Space} {Ω : Set Space}

lemma nearer {l : FormH} (s : Support Ω o a b c d l)
    (nz : J a b d o ≠ 0) (hx : 0 < l (hom x)) :
    J a b d x = J a b d o := by
  have e := congrArg sgn (height (nzJ nz) l s.a0 s.b0 s.d0 s.pos.ne' (hom x))
  rw [sgn_mul,sgn_pos s.pos,one_mul,sgn_mul,sgn_pos hx,one_mul] at e
  exact e

theorem halves (h : Picture p o Ω) (both : Both p) (flat : Planar p) :
    Realizes 2 (outside p o) := by
  obtain ⟨l,s⟩ := h.upper.cap
  obtain ⟨m,t⟩ := h.lower.cap
  have x := open_of_volume (h.good.2.1 0) s (h.points 7) both.1
  have z := open_of_volume (h.good.2.1 6) t (h.points 5) both.2
  have j0 : J (p 3) (p 2) (p 0) (p 7) = sense p o 0 := nearer s (h.good.2.1 0) x
  have j6 : J (p 9) (p 8) (p 10) (p 5) = sense p o 6 := nearer t (h.good.2.1 6) z
  have q := plate h ⟨l,s,x⟩ flat
  have u := h.upper
  have v := h.lower
  have A := wrap u.roof q u.xy u.yz u.zw u.wx (j0.symm ▸ h.good.2.1 0)
  have B := wrap v.roof q.rot.rot v.xy v.yz v.zw v.wx (j6.symm ▸ h.good.2.1 6)
  apply (A.add B).pointwise
  intro e
  have a := h.good.1
  rw [j0,j6]
  have t2 : e.quad (p 1) (p 0) (p 4) (p 5) = -footprint p e 2 :=
    ((a 2).rot.rot.flipQ e).trans (by rw [(a 2).rot.rotQ,(a 2).rotQ];rfl)
  have t3 : e.quad (p 0) (p 3) (p 7) (p 4) = footprint p e 3 := (a 3).rotQ e
  have t4 : e.quad (p 2) (p 1) (p 5) (p 6) = -footprint p e 4 :=
    ((a 4).rot.rot.rot.flipQ e).trans (by rw [(a 4).rot.rot.rotQ,(a 4).rot.rotQ,(a 4).rotQ];rfl)
  have t5 : e.quad (p 10) (p 9) (p 5) (p 6) = -footprint p e 5 :=
    ((a 5).rot.rot.rot.flipQ e).trans (by rw [(a 5).rot.rot.rotQ,(a 5).rot.rotQ,(a 5).rotQ];rfl)
  have t8 : e.quad (p 11) (p 10) (p 6) (p 7) = -footprint p e 8 := (a 8).flipQ e
  have t9 : e.quad (p 8) (p 11) (p 7) (p 4) = footprint p e 9 := by
    exact ((a 9).rot.rot.rotQ e).trans (((a 9).rot.rotQ e).trans ((a 9).rotQ e))
  have qw : e.quad (p 5) (p 4) (p 7) (p 6) = e.quad (p 7) (p 6) (p 5) (p 4) :=
    (q.rot.rotQ e).trans (q.rotQ e)
  have t0 : e.quad (p 3) (p 2) (p 1) (p 0) = footprint p e 0 := rfl
  have t1 : e.quad (p 3) (p 2) (p 6) (p 7) = footprint p e 1 := rfl
  have t6 : e.quad (p 9) (p 8) (p 11) (p 10) = footprint p e 6 := rfl
  have t7 : e.quad (p 9) (p 8) (p 4) (p 5) = footprint p e 7 := rfl
  unfold outside walls
  rw [ring_sum,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,qw]
  rw [show sense p o = fun i => winding i * sense p o 0 from funext h.good.2.2]
  simp only [winding]
  ring
end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem halves_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) (w : Planar p) :
    ∃ t : Fin 2 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) :=
  finish e k c h r (halves (picture (embedded e) k c h
    (original (embedded e) (View.of_convex k c h) (regular r))) b w)
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.halves_intact
