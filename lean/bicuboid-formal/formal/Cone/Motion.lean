import Cone.Distance
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 1300000

structure Plan (o a b c d x y z w i j k r : Space) where
  f : Roof
  s : Steps f
  l : FormH
  n : FormH
  matched : Matches f a b c d x y z w
  level : Level f l
  high : 0 < l (hom o)
  light : Light f s o i j k r n

variable {o a b c d x y z w i j k r : Space} {Ω : Set Space}

lemma prepare (main : Skin Ω o a b c d x y z w)
    (far : Deck i j k r x y z w) (nz : J a b d o ≠ 0)
    (op : ∃ l, Support Ω o a b c d l ∧ 0 < l (hom x))
    (ha : a ∈ Ω) (hb : b ∈ Ω) (hi : i ∈ Ω) (hj : j ∈ Ω) (hk : k ∈ Ω) (hr : r ∈ Ω) :
    Nonempty (Plan o a b c d x y z w i j k r) := by
  obtain ⟨l,h,x0⟩ := op
  obtain ⟨f,p,lv⟩ := normalize main.toDeck l h x0 nz
  obtain ⟨s⟩ := f.exists_steps
  obtain ⟨u,hu⟩ := main.side
  obtain ⟨v,hv⟩ := main.other
  obtain ⟨n,hn⟩ := light p s hu hv ha hb hi hj hk hr far
  exact ⟨⟨f,s,l,n,p,lv,h.pos,hn⟩⟩

lemma Rep.from_pos {l : FormH} {X : H} (h : Rep X x) (j : 0 < l X) : 0 < l (hom x) := by
  rw [h.eq,map_smul,smul_eq_mul] at j
  exact pos_of_mul_pos_right j h.1.le

namespace Plan
variable (h : Plan o a b c d x y z w i j k r)
def land (L : H) := stepAt h.n L
lemma enough : ∃ L, Room h.f h.s o h.l L :=
  room h.f h.s o h.high h.matched.a'.1 h.matched.b'.1 h.matched.c'.1 h.matched.d'.1
lemma nx : 0 < h.n (hom x) := h.matched.x'.from_pos
  (h.light.nx.symm ▸ mul_pos h.f.ha h.s.hu)
lemma ny : 0 < h.n (hom y) := h.matched.y'.from_pos
  (h.light.ny.symm ▸ mul_pos h.f.hb h.s.hv)
lemma nz : 0 < h.n (hom z) := h.matched.z'.from_pos
  (h.light.nz.symm ▸ mul_pos h.f.hc h.s.hv)
lemma nw : 0 < h.n (hom w) := h.matched.w'.from_pos
  (h.light.nw.symm ▸ mul_pos h.f.hd h.s.hu)

variable {L : H} (hl : Room h.f h.s o h.l L)
include hl

lemma waist :
    Rep (h.f.MX h.s L) (h.land L x) ∧ Rep (h.f.MY h.s L) (h.land L y) ∧
    Rep (h.f.MZ h.s L) (h.land L z) ∧ Rep (h.f.MW h.s L) (h.land L w) := by
  simp only [Roof.MX,Roof.MY,Roof.MZ,Roof.MW,←h.light.nx,←h.light.ny,←h.light.nz,←h.light.nw]
  exact ⟨h.matched.x'.pushed h.n L hl.orig.1 (h.matched.x'.pos h.nx),
    h.matched.y'.pushed h.n L hl.orig.1 (h.matched.y'.pos h.ny),
    h.matched.z'.pushed h.n L hl.orig.1 (h.matched.z'.pos h.nz),
    h.matched.w'.pushed h.n L hl.orig.1 (h.matched.w'.pos h.nw)⟩

lemma outer : Lifted o a b c d x y z w
    (dropH (h.f.E h.s L)) (dropH (h.f.F h.s L)) (dropH (h.f.G h.s L)) (dropH (h.f.J h.s L))
    (h.land L x) (h.land L y) (h.land L z) (h.land L w) := by
  have t := height h.f.nz h.l h.level.a0 h.level.b0 h.level.d0
    (by rw [h.level.x1]; exact one_ne_zero) L
  rw [h.level.x1,one_mul] at t
  have roof := h.f.cap h.s L h.n h.light.na h.light.nb h.light.nd h.light.np
    (hl.orig.pos h.light.no) hl.high t
  obtain ⟨px,py,pz,pw⟩ := h.waist hl
  have ea : Rep (h.f.E h.s L) (dropH (h.f.E h.s L)) := ⟨hl.e,rfl⟩
  have eb : Rep (h.f.F h.s L) (dropH (h.f.F h.s L)) := ⟨hl.b,rfl⟩
  have ec : Rep (h.f.G h.s L) (dropH (h.f.G h.s L)) := ⟨hl.c,rfl⟩
  have ed : Rep (h.f.J h.s L) (dropH (h.f.J h.s L)) := ⟨hl.d,rfl⟩
  have p := h.matched
  exact ⟨convertStep roof p.a' p.b' p.c' p.d' ea eb ec ed hl.orig,
    convertStep (h.f.panel h.s L).1 p.a' p.b' p.y' p.x' ea eb py px hl.orig,
    convertStep (h.f.rightSide h.s L) p.b' p.c' p.z' p.y' eb ec pz py hl.orig,
    convertStep (h.f.rear h.s L) p.c' p.d' p.w' p.z' ec ed pw pz hl.orig,
    convertStep (h.f.leftSide h.s L) p.d' p.a' p.x' p.w' ed ea px pw hl.orig⟩

lemma other (far : Deck i j k r x y z w) :
    Lifted o i j k r x y z w (h.land L i) (h.land L j) (h.land L k) (h.land L r)
      (h.land L x) (h.land L y) (h.land L z) (h.land L w) :=
  back far hl.orig h.light.ni h.light.nj h.light.nk h.light.nr h.nx h.ny h.nz h.nw

lemma tune : Alike (dropH (h.f.E h.s L)) (dropH (h.f.F h.s L))
    (dropH (h.f.G h.s L)) (dropH (h.f.J h.s L)) (h.land L y) (h.land L x) := by
  obtain ⟨px,py,_⟩ := h.waist hl
  rw [←px.2,←py.2]
  exact h.f.tuned h.s L hl.e hl.b hl.c hl.d px.1 py.1

lemma preserves (p : Alike k r i j w z) : Alike (h.land L k) (h.land L r) (h.land L i)
    (h.land L j) (h.land L w) (h.land L z) :=
  p.map (push h.n L) (pushed hl.orig.1 h.light.nk) (pushed hl.orig.1 h.light.nr)
    (pushed hl.orig.1 h.light.ni) (pushed hl.orig.1 h.light.nj)
    (pushed hl.orig.1 h.nw) (pushed hl.orig.1 h.nz)
end Plan

end
end HexMesh.Cone.Collar
