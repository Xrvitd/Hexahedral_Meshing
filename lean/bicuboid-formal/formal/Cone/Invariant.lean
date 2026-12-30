import Cone.Spokes
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

lemma long₁ (p : Positions) : Same p 2 3 ↔ Alike (p 4) (p 0) (p 1) (p 5) (p 3) (p 7) := by
  constructor
  · rintro ⟨q,⟨s,t,e⟩,⟨u,v,w⟩⟩;exact ⟨q,s,t,u,v,e,w⟩
  · rintro ⟨q,s,t,u,v,e,w⟩;exact ⟨q,⟨s,t,e⟩,⟨u,v,w⟩⟩

lemma long₂ {p : Positions} {o : Space} (ad : Admissible p o) :
    Same p 8 9 ↔ Alike (p 7) (p 11) (p 10) (p 6) (p 8) (p 4) := by
  have h : D (p 11) (p 7) (p 6) (p 10) := ad.1 8
  constructor
  · rintro ⟨q,⟨s,t,e⟩,⟨u,v,w⟩⟩
    exact Alike.rev h (ad.2.1 8) ⟨q,s,t,u,v,e,w⟩
  · intro a
    have nz : J (p 7) (p 11) (p 6) o ≠ 0 := by
      unfold J orient; rw [swap₂,sgn_minus,h.next];exact neg_ne_zero.mpr (ad.2.1 8)
    obtain ⟨q,s,t,u,v,e,w⟩ := a.rev h.rot.flip nz
    exact ⟨q,⟨s,t,e⟩,⟨u,v,w⟩⟩

variable {p t : Positions} {o : Space}
theorem Layer.invariant (layer : Layer p t o) (ad : Admissible p o) (warp : ¬Planar p) :
    (Same t 2 3 ↔ Same p 2 3) ∧ (Same t 8 9 ↔ Same p 8 9) := by
  obtain ⟨_,a,b,c,d⟩ := layer.rays ad warp
  rw [long₁ t,long₁ p,long₂ (layer.inside ad),long₂ ad]
  refine ⟨SpanStep.hold (layer 2) (layer 3) (ad.2.1 2) (ad.2.1 3) a b d,?_⟩
  exact SpanStep.hold (layer 8).rot.flip (layer 9).rot.flip
    (by unfold J orient; rw [swap₂,sgn_minus]; erw [(layer 8).low.next]; exact neg_ne_zero.mpr (ad.2.1 8))
    (by unfold J orient; rw [swap₂,sgn_minus]; erw [(layer 9).low.next]; exact neg_ne_zero.mpr (ad.2.1 9))
    d c a

theorem Layer.limit (layer : Layer p t o) (ad : Admissible p o) (warp : ¬Planar p)
    (top : ¬Same p 2 3) (bot : ¬Same p 8 9) (m : Mask) (ok : m.Allowed t) :
    m.count ≤ 3 ∧ 518 ≤ 10 + m.size := by
  obtain ⟨up,low⟩ := layer.invariant ad warp
  have b : m.b = false := Bool.eq_false_iff.mpr (fun h => top (up.mp (ok.2.1 h)))
  have e : m.e = false := Bool.eq_false_iff.mpr (fun h => bot (low.mp (ok.2.2.2.2 h)))
  have h : m.count ≤ 3 := by
    unfold Mask.count;rw [b,e]
    cases m.a <;> cases m.c <;> cases m.d <;> decide
  exact ⟨h,by have r := cost m; omega⟩
end
end HexMesh.Cone.Collar
