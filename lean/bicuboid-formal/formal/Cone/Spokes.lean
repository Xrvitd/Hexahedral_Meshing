import Cone.Locked

/-! Longitudinal compatibility cannot be created or destroyed by a ten-cell layer
when the input waist is not planar. No assumptions on waist shape after the step. -/
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 2400
variable {a b c d e f g h x y u v o : Space} {L : H}

def SpanStep (a b c d e f g h o : Space) :=
  Rise (hom a) (hom b) (hom c) (hom d) (hom e) (hom f) (hom g) (hom h) (hom o)

lemma SpanStep.above (m : SpanStep a b c d e f g h o)
    (n : J a b d o ≠ 0) : plane (hom e) (hom f) (hom h) (hom a) ≠ 0 := by
  have t : J e f h a = - J a b d e := by
    rw [cir e f h a,cir e h a f,jump m.ab.flip m.da.rot, cir a e b d]
  have n' : J a b d e ≠ 0 := by rw [show J a b d e = J a b d o from m.depth];exact n
  exact nzJ (t.symm ▸ neg_ne_zero.mpr n')

lemma SpanStep.hold
    (m : SpanStep a b c d e f g h o) (n : SpanStep a b y x e f v u o)
    (nz : J a b d o ≠ 0) (nz' : J a b x o ≠ 0)
    (ar : Ray (hom a) (hom e) L) (dr : Ray (hom d) (hom h) L) (xr : Ray (hom x) (hom u) L) :
    Alike e f g h v u ↔ Alike a b c d y x := by
  constructor
  · obtain ⟨p⟩ := ar.shadow m.ab
    obtain ⟨q⟩ := dr.shadow m.cd.rot.flip
    obtain ⟨r⟩ := xr.shadow n.cd.rot.flip
    exact p.reflect q r m.low n.low nz (ar.off (m.off nz)) (ar.off (n.off nz'))
  · obtain ⟨p⟩ := ar.back.shadow m.ab.flip.rot
    obtain ⟨q⟩ := dr.back.shadow m.cd.rot.rot
    obtain ⟨r⟩ := xr.back.shadow n.cd.rot.rot
    exact p.reflect q r m.high n.high (by unfold J orient; rw [m.turn];exact nz) (ar.back.off (m.above nz))
      (ar.back.off (n.above nz'))
end
end HexMesh.Cone.Collar
