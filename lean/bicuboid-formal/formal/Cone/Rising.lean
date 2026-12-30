import Cone.Looking
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 2400000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}


/-- The first coefficient on this cap is smaller than the adjacent one. -/
def Rising (p : Positions) := Ahead (p 9) (p 8) (p 11) (p 10) (p 4) (p 5)
lemma rising_lt {q : Face → Shape} (e : Rising p) (h : Ordered p o q) :
    (q 6).b < (q 7).b := by
  obtain ⟨r,s,t,v,w,z,a,l,u⟩ := e
  rw [← (checked h 6 r).mp ⟨s,t,l⟩,← (checked h 7 v).mp ⟨w,z,u⟩]
  exact a

lemma Motor.rising {f : Roof} (h : Motor p o f) {L : H} (z : Vault f h.g o h.l L) (r : Rising p) :
    Rising (h.move L) :=
  Ahead.map r (push h.n L) (pushed z.orig.1 h.illum.nk) (pushed z.orig.1 h.illum.nr)
    (pushed z.orig.1 h.illum.ni) (pushed z.orig.1 h.illum.nj)
    (pushed z.orig.1 h.nw) (pushed z.orig.1 h.nz)

lemma Motor.tie {f : Roof} (h : Motor p o f) {L : H} (z : Vault f h.g o h.l L) (r : Same p 6 7) :
    Same (h.move L) 6 7 := by
  obtain ⟨t,⟨s,u,v⟩,⟨i,j,k⟩⟩ := r
  have w : Alike (p 9) (p 8) (p 11) (p 10) (p 4) (p 5) := ⟨t,s,u,i,j,v,k⟩
  exact bottomSame (w.map (push h.n L) (pushed z.orig.1 h.illum.nk) (pushed z.orig.1 h.illum.nr)
    (pushed z.orig.1 h.illum.ni) (pushed z.orig.1 h.illum.nj)
    (pushed z.orig.1 h.nw) (pushed z.orig.1 h.nz))

lemma invert_coeff {a b c d : Space} {r s t : ℝ} (pr : 0 < r)
    (h : hom a + s • hom c = r • hom b + t • hom d) :
    hom b + (r⁻¹*t) • hom d = r⁻¹ • hom a + (r⁻¹*s) • hom c := by
  have e := congrArg (fun x : H => r⁻¹ • x) h.symm
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ pr.ne',one_smul] using e

lemma rotate_rising (ad : Admissible p o) :
    Rising p ∨ Same p 6 7 ∨ Rising (mirror p) := by
  obtain ⟨q,h⟩ := ad.order
  obtain ⟨r,s,u⟩ := (checked h 6 _).mpr rfl
  obtain ⟨t,v,w⟩ := (checked h 7 _).mpr rfl
  change hom (p 9)+r • hom (p 11)=(q 6).b • hom (p 8)+s • hom (p 10) at u
  change hom (p 9)+t • hom (p 4)=(q 7).b • hom (p 8)+v • hom (p 5) at w
  rcases lt_trichotomy (q 6).b (q 7).b with lo|eq|hi
  · exact .inl ⟨_,_,_,_,_,_,lo,u,w⟩
  · exact .inr (.inl ((exact_test h _ _).mpr eq))
  · exact .inr (.inr ⟨_,_,_,_,_,_,(inv_lt_inv₀ (q 6).hb (q 7).hb).mpr hi,
      invert_coeff (q 6).hb u,invert_coeff (q 7).hb w⟩)

end
end HexMesh.Cone.Collar
