import Cone.Ferry
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
variable {p : Positions} {o : Space} {Ω : Set Space} {f : Roof}
namespace Motor
variable (h : Motor p o f) {L : H} (z : Vault f h.g o h.l L) (b : LowerPlan p o)
include z
lemma carry_matches :
    let t := h.move L
    Matches (b.f.trans (push h.n L) (h.invert z))
      (t 9) (t 8) (t 11) (t 10) (t 5) (t 4) (t 7) (t 6) := by
  intro t
  have m := b.matched
  exact ⟨m.a'.pushed _ _ z.orig.1 (m.a'.pos h.illum.nk),
    m.b'.pushed _ _ z.orig.1 (m.b'.pos h.illum.nr),
    m.c'.pushed _ _ z.orig.1 (m.c'.pos h.illum.ni),
    m.d'.pushed _ _ z.orig.1 (m.d'.pos h.illum.nj),
    m.x'.pushed _ _ z.orig.1 (m.x'.pos h.nz),
    m.y'.pushed _ _ z.orig.1 (m.y'.pos h.nw),
    m.z'.pushed _ _ z.orig.1 (m.z'.pos h.nx),
    m.w'.pushed _ _ z.orig.1 (m.w'.pos h.ny)⟩

lemma carry_level :
    Level (b.f.trans (push h.n L) (h.invert z)) (carried h.n L b.l) := by
  have eq := carried_push (z.orig.pos h.illum.no) b.l
  exact ⟨(eq b.f.A).trans b.level.a0,(eq b.f.B).trans b.level.b0,
    (eq b.f.D).trans b.level.d0,(eq b.f.X).trans b.level.x1⟩

lemma follow (fr : Picture p o Ω) :
    ∃ u : LowerPlan (h.move L) o, u.f = b.f.trans (push h.n L) (h.invert z) ∧ u.s.u = b.s.u := by
  let t := h.move L
  have inn : Admissible t o := (h.layer z fr.good).inside fr.good
  have lo := fr.lower
  have v := fr.points
  obtain ⟨m,m0⟩ := lo.side
  obtain ⟨r,r0⟩ := lo.other
  have mm : Support (range t) o (t 8) (t 11) (t 7) (t 4) (carried h.n L m) :=
    m0.move z.orig h.illum.no h.illum.nr h.illum.ni h.nx h.nw
      (h.lit z m (fun u => m0.nonneg _ (v u)) (.inl m0.c0) (.inr m0.d0))
  have mr : Support (range t) o (t 10) (t 9) (t 5) (t 6) (carried h.n L r) :=
    r0.move z.orig h.illum.no h.illum.nj h.illum.nk h.nz h.ny
      (h.lit z r (fun u => r0.nonneg _ (v u)) (.inr r0.d0) (.inl r0.c0))
  let f' := b.f.trans (push h.n L) (h.invert z)
  let s := b.s.trans (push h.n L) (h.invert z)
  have pf := h.carry_matches z b
  have lvl := h.carry_level z b
  obtain ⟨n,hn⟩ := light pf s mm mr (mem_range_self _) (mem_range_self _)
    (mem_range_self _) (mem_range_self _) (mem_range_self _) (mem_range_self _) (panels inn).1.turn2
  exact ⟨⟨f',s,_,n,pf,lvl,carried_apex z.orig h.illum.no b.high,hn⟩,rfl,rfl⟩
end Motor
end
end HexMesh.Cone.Collar
