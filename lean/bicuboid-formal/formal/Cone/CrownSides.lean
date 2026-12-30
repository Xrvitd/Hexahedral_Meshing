import Cone.CrownAim
namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}


structure Signed (a b c d x : Space) (z : ℤ) : Prop where
  d' : D a b c d
  sign : J a b d x = z

variable {a b c d e f g h : Space} {z : ℤ}
lemma Signed.rot (v : Signed a b c d x z) : Signed b c d a x z :=
  ⟨v.d'.rot,(v.d'.shift x).trans v.sign⟩
lemma Signed.flip (v : Signed a b c d x z) : Signed a d c b x (-z) :=
  ⟨v.d'.flip,(invK _ _ _ _).trans (congrArg Neg.neg v.sign)⟩

namespace Inside
variable (u : Inside p o n x) (s : Setting p o Ω) (t : Dial p o n)
include u s t

lemma cap : Signed (moved p o n 7) (moved p o n 6) (moved p o n 5) (moved p o n 4) x
    (sense p o 0) := by
  obtain ⟨l,⟨a,b,d,r,_⟩,v⟩ := u.lid
  have w := t.step s
  refine ⟨w.high,?_⟩
  have q : D (p 7) (p 4) (moved p o n 4) (moved p o n 7) := Diag.flip (Diag.rot w.da)
  have y : D (p 7) (p 6) (moved p o n 6) (moved p o n 7) := w.ab
  change J _ _ _ x = _
  rw [viewed a b d v r,opposite y q]
  have j : J (p 7) (p 6) (p 4) (moved p o n 7) = J (p 7) (p 6) (p 4) o := w.depth
  rw [j,s.sign,_root_.neg_neg]

lemma wall (i : Index) :
    Signed (moved p o n (wi i)) (moved p o n (wi (i+1))) (p (wi (i+1))) (p (wi i)) x
      (-sense p o 0) := by
  obtain ⟨l,⟨a,b,d,r,_⟩,v⟩ := u.side i
  have j : J (p (wi i)) (p (wi (i+1))) (p (wi (i+3))) o = -sense p o 0 := by
    have w : D (p 7) (p 6) (p 5) (p 4) := s.waist
    fin_cases i
    · exact s.sign
    · exact (w.shift o).trans s.sign
    · exact (w.rot.shift o).trans ((w.shift o).trans s.sign)
    · exact (w.rot.rot.shift o).trans ((w.rot.shift o).trans ((w.shift o).trans s.sign))
  have k := radial_step (waist_at s.waist i) (Rep.unit o) (t.pos _) (t.pos _) (t.pos _) (t.pos _)
  have q : D (p (wi i)) (p (wi (i+1))) (moved p o n (wi (i+1))) (moved p o n (wi i)) :=
    k.ab
  refine ⟨q.flip.rot,?_⟩
  rw [viewed a b d v r,q.flip.shift,cir (p (wi i)) (moved p o n (wi i))]
  exact Eq.trans k.depth j

theorem admissible : Admissible (rest p o n) x ∧ sense (rest p o n) x = sense p o := by
  let q := rest p o n
  have ad := s.picture.good
  obtain ⟨m,zero,v,k⟩ := u.floor
  have low (i : Face) (h : 5 ≤ i) :
      D (q (face i).a) (q (face i).b) (q (face i).c) (q (face i).d) ∧
      sense q x i = sense p o i := by
    have un (j : Shell.Id) (r : 4 ≤ j) : q j = p j := by
      fin_cases j <;> first | rfl | (exfalso;exact (by decide : ¬_) r)
    have a := (by decide : ∀ i : Face, 5 ≤ i → 4 ≤ (face i).a) i h
    have b := (by decide : ∀ i : Face, 5 ≤ i → 4 ≤ (face i).b) i h
    have c := (by decide : ∀ i : Face, 5 ≤ i → 4 ≤ (face i).c) i h
    have d := (by decide : ∀ i : Face, 5 ≤ i → 4 ≤ (face i).d) i h
    unfold sense
    rw [un _ a,un _ b,un _ c,un _ d]
    exact ⟨ad.1 i,viewed (zero _ a) (zero _ b) (zero _ d) k v⟩
  have full (i : Face) :
      D (q (face i).a) (q (face i).b) (q (face i).c) (q (face i).d) ∧
      sense q x i = sense p o i := by
    by_cases h : 5 ≤ i
    · exact low i h
    have a := u.cap s t
    have b := u.wall s t 0
    have c := (u.wall s t 2).rot.rot.flip
    have d := (u.wall s t 3).rot.rot.rot
    have e := (u.wall s t 1).flip.rot
    rw [ad.2.2]
    fin_cases i <;> try exact False.elim (h (by decide))
    · exact ⟨a.d',a.sign.trans (one_mul _).symm⟩
    · exact ⟨b.d',b.sign.trans (neg_one_mul _).symm⟩
    · exact ⟨c.d',c.sign.trans ((_root_.neg_neg _).trans (one_mul _).symm)⟩
    · exact ⟨d.d',d.sign.trans (neg_one_mul _).symm⟩
    · exact ⟨e.d',e.sign.trans ((_root_.neg_neg _).trans (one_mul _).symm)⟩
  have key : sense q x = sense p o := funext fun i => (full i).2
  exact ⟨⟨fun i => (full i).1,fun i => (full i).2.symm ▸ ad.2.1 i,
    fun i => by change sense q x i = winding i * sense q x 0;rw [key,ad.2.2 i]⟩,key⟩
end Inside
end
end HexMesh.Cone.Collar.Crown
