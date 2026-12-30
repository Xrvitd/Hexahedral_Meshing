import Cone.Strides
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 1700000

structure Motor (p : Positions) (o : Space) (f : Roof) where
  g : Glide f
  n : FormH
  l : FormH
  matched : Matches f (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4)
  level : Level f l
  high : 0 < l (hom o)
  illum : Beam f g o (p 11) (p 10) (p 9) (p 8) n

namespace Motor
variable {p : Positions} {o : Space} {f : Roof} (h : Motor p o f)
def land (L : H) := stepAt h.n L
def move (L : H) : Positions :=
  ![dropH (h.g.K L),dropH (h.g.G L),dropH (h.g.F L),dropH (h.g.E L),
    h.land L (p 4),h.land L (p 5),h.land L (p 6),h.land L (p 7),
    h.land L (p 8),h.land L (p 9),h.land L (p 10),h.land L (p 11)]

lemma enough : ∃ L, Vault f h.g o h.l L :=
  vault f h.g o h.high h.matched.a'.1 h.matched.b'.1 h.matched.c'.1 h.matched.d'.1
lemma nx : 0 < h.n (hom (p 7)) := h.matched.x'.from_pos (h.illum.nx.symm ▸ h.g.pp)
lemma ny : 0 < h.n (hom (p 6)) := h.matched.y'.from_pos (h.illum.ny.symm ▸ h.g.pq)
lemma nz : 0 < h.n (hom (p 5)) := h.matched.z'.from_pos (h.illum.nz.symm ▸ h.g.pr)
lemma nw : 0 < h.n (hom (p 4)) := h.matched.w'.from_pos (h.illum.nw.symm ▸ h.g.pw')

variable {L : H} (z : Vault f h.g o h.l L)
include z
lemma waist :
    Rep (h.g.MX L) (h.move L 7) ∧ Rep (h.g.MY L) (h.move L 6) ∧
    Rep (h.g.MZ L) (h.move L 5) ∧ Rep (h.g.MW L) (h.move L 4) := by
  simp only [Glide.MX,Glide.MY,Glide.MZ,Glide.MW,←h.illum.nx,←h.illum.ny,←h.illum.nz,←h.illum.nw]
  exact ⟨h.matched.x'.pushed h.n L z.orig.1 (h.matched.x'.pos h.nx),
    h.matched.y'.pushed h.n L z.orig.1 (h.matched.y'.pos h.ny),
    h.matched.z'.pushed h.n L z.orig.1 (h.matched.z'.pos h.nz),
    h.matched.w'.pushed h.n L z.orig.1 (h.matched.w'.pos h.nw)⟩

lemma layer (ad : Admissible p o) : Layer p (h.move L) o := by
  have t := height f.nz h.l h.level.a0 h.level.b0 h.level.d0
    (by rw [h.level.x1]; exact one_ne_zero) L
  rw [h.level.x1,one_mul] at t
  have roof := h.g.cap L h.n h.illum.na h.illum.nb h.illum.nd h.illum.np
    (z.orig.pos h.illum.no) z.high t
  obtain ⟨px,py,pz,pw⟩ := h.waist z
  have ea : Rep (h.g.E L) (h.move L 3) := ⟨z.e,rfl⟩
  have eb : Rep (h.g.F L) (h.move L 2) := ⟨z.b,rfl⟩
  have ec : Rep (h.g.G L) (h.move L 1) := ⟨z.c,rfl⟩
  have ed : Rep (h.g.K L) (h.move L 0) := ⟨z.d,rfl⟩
  have m := h.matched
  refine two_sides ⟨convertStep roof m.a' m.b' m.c' m.d' ea eb ec ed z.orig,
    convertStep (h.g.panel L).1 m.a' m.b' m.y' m.x' ea eb py px z.orig,
    convertStep (h.g.side L).1 m.b' m.c' m.z' m.y' eb ec pz py z.orig,
    convertStep (h.g.back L) m.c' m.d' m.w' m.z' ec ed pw pz z.orig,
    convertStep (h.g.left L) m.d' m.a' m.x' m.w' ed ea px pw z.orig⟩ ?_
  exact back (panels ad).2 z.orig h.illum.nk h.illum.nr h.illum.ni h.illum.nj h.nz h.nw h.nx h.ny

lemma tune : Alike (h.move L 3) (h.move L 2) (h.move L 1) (h.move L 0) (h.move L 6) (h.move L 7) := by
  obtain ⟨px,py,_⟩ := h.waist z
  rw [←px.2,←py.2]
  exact h.g.tuned L z.e z.b z.c z.d px.1 py.1

lemma extra {α β γ δ : ℝ} (ha : 0 < α) (ok : (1+h.g.q)*α = (1+h.g.r)*β)
    (eq : α • f.Y + γ • hom (p 9) = β • f.Z + δ • hom (p 10)) :
    Same (h.move L) 4 5 := by
  obtain ⟨_,py,pz,_⟩ := h.waist z
  have u := (Rep.unit _).pushed h.n L z.orig.1 h.illum.nk
  have v := (Rep.unit _).pushed h.n L z.orig.1 h.illum.nj
  have other := congrArg (push h.n L) eq
  simp only [map_add,map_smul] at other
  have uy : push h.n L f.Y = h.g.MY L := by rw [pushing,h.illum.ny];rfl
  have uz : push h.n L f.Z = h.g.MZ L := by rw [pushing,h.illum.nz];rfl
  rw [uy,uz] at other
  obtain ⟨w,s,t,a,b,i,j⟩ := h.g.matchSide L z.b z.c py pz u v ha ok other
  exact ⟨w,⟨s,t,i⟩,⟨a,b,j⟩⟩
end Motor
end
end HexMesh.Cone.Collar
